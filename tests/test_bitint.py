#!/usr/bin/env python3
"""Tests for unified (sign, N) integer model & C23 _BitInt(N) (Stage A)."""
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.getcwd()
STAGE1 = os.path.join(ROOT, "otcc_py.py")
SRC_C = os.path.join(ROOT, "otcc_py.c")


def find_c23_compiler():
    """Find a C23 compiler supporting _BitInt (clang or python3 -m ziglang cc)."""
    for cmd in (["clang", "-std=c23", "-O2", "-w"],
                [sys.executable, "-m", "ziglang", "cc", "-std=c23", "-O2", "-w"]):
        try:
            with tempfile.TemporaryDirectory() as td:
                src = os.path.join(td, "t.c")
                out = os.path.join(td, "t")
                with open(src, "w") as f:
                    f.write("int main(void){unsigned _BitInt(30) x=1; return (int)x-1;}\n")
                r = subprocess.run(cmd + [src, "-o", out], input=b"",
                                   capture_output=True)
                if r.returncode == 0:
                    r2 = subprocess.run([out], input=b"", capture_output=True)
                    if r2.returncode == 0:
                        return cmd
        except Exception:
            pass
    return None


def compile_and_run_py(c_src, td, name, flags=None, check_stderr_empty=True,
                       stdin_bytes=b"", stage0_san=None):
    """Compile with otcc_py.py (and optionally stage0_san) and run Python output."""
    flags = flags or []
    cp = subprocess.run(
        [sys.executable, STAGE1, "--src", name] + flags,
        input=c_src.encode("utf-8"),
        capture_output=True,
    )
    assert cp.returncode == 0, f"{name}: compile failed:\n{cp.stderr.decode()}"
    if check_stderr_empty:
        assert cp.stderr == b"", f"{name}: unexpected compiler stderr:\n{cp.stderr.decode()}"
    if stage0_san is not None:
        cs = subprocess.run(
            [stage0_san, "--src", name] + flags,
            input=c_src.encode("utf-8"),
            capture_output=True,
        )
        assert cs.returncode == 0, f"{name}: stage0_san failed:\n{cs.stderr.decode()}"
        assert cs.stdout == cp.stdout, f"{name}: stage0_san output differs from otcc_py.py"
    py_path = os.path.join(td, name + ".py")
    with open(py_path, "wb") as f:
        f.write(cp.stdout)
    r = subprocess.run(
        [sys.executable, py_path],
        input=stdin_bytes,
        capture_output=True,
    )
    # Cross-check identical behavior under --no-inline
    cp_ni = subprocess.run(
        [sys.executable, STAGE1, "--src", name, "--no-inline"] + flags,
        input=c_src.encode("utf-8"),
        capture_output=True,
    )
    assert cp_ni.returncode == 0, f"{name} (--no-inline): compile failed:\n{cp_ni.stderr.decode()}"
    py_ni = os.path.join(td, name + ".noinline.py")
    with open(py_ni, "wb") as f:
        f.write(cp_ni.stdout)
    r_ni = subprocess.run(
        [sys.executable, py_ni],
        input=stdin_bytes,
        capture_output=True,
    )
    assert r_ni.returncode == r.returncode, f"{name}: --no-inline rc {r_ni.returncode} != {r.returncode}"
    assert r_ni.stdout == r.stdout, f"{name}: --no-inline stdout mismatch"
    assert r_ni.stderr == r.stderr, f"{name}: --no-inline stderr mismatch"
    return cp, r, cp.stdout.decode("utf-8")


def compile_and_run_cc(cc_cmd, c_src, td, name, stdin_bytes=b""):
    c_path = os.path.join(td, name)
    bin_path = os.path.join(td, name + ".bin")
    hdr = "#include <stdio.h>\n#include <stdlib.h>\n#include <limits.h>\n"
    with open(c_path, "w") as f:
        f.write(hdr + c_src)
    r = subprocess.run(cc_cmd + [c_path, "-o", bin_path], input="",
                       capture_output=True, text=True)
    assert r.returncode == 0, f"{name}: ref cc failed:\n{r.stderr}"
    run = subprocess.run([bin_path], input=stdin_bytes, capture_output=True)
    assert run.returncode == 0, f"{name}: ref bin failed:\n{run.stderr.decode()}"
    return run.stdout.decode("utf-8")


def main():
    c23_cc = find_c23_compiler()
    gcc_cc = ["gcc", "-O2", "-w"]

    with tempfile.TemporaryDirectory() as td:
        # Build stage0 with ASan+UBSan to check otcc_py.c itself on all new tests
        stage0_san = os.path.join(td, "stage0_san")
        r_san = subprocess.run(
            ["gcc", "-O1", "-g", "-fsanitize=address,undefined",
             "-fno-sanitize-recover=all", SRC_C, "-o", stage0_san],
            input="", capture_output=True, text=True,
        )
        if r_san.returncode != 0:
            stage0_san = None

        # 1. sizeof for N = 1, 2, 8, 9, 16, 17, 30, 32, 33, 64 (u and s) + BITINT_MAXWIDTH
        c_sizeof = r"""
#define W12 12
int main() {
    printf("MAX=%d\n", BITINT_MAXWIDTH);
    printf("u: %d %d %d %d %d %d %d %d %d %d\n",
        (int)sizeof(unsigned _BitInt(1)),
        (int)sizeof(unsigned _BitInt(2)),
        (int)sizeof(unsigned _BitInt(8)),
        (int)sizeof(unsigned _BitInt(9)),
        (int)sizeof(unsigned _BitInt(16)),
        (int)sizeof(unsigned _BitInt(17)),
        (int)sizeof(unsigned _BitInt(30)),
        (int)sizeof(unsigned _BitInt(32)),
        (int)sizeof(unsigned _BitInt(33)),
        (int)sizeof(unsigned _BitInt(64)));
    printf("s: %d %d %d %d %d %d %d %d %d\n",
        (int)sizeof(_BitInt(2)),
        (int)sizeof(signed _BitInt(8)),
        (int)sizeof(_BitInt(9)),
        (int)sizeof(_BitInt(16)),
        (int)sizeof(_BitInt(17)),
        (int)sizeof(_BitInt(30)),
        (int)sizeof(_BitInt(32)),
        (int)sizeof(_BitInt(33)),
        (int)sizeof(_BitInt(64)));
    printf("expr: %d %d\n",
        (int)sizeof(unsigned _BitInt(W12 + 4)),
        (int)sizeof(_BitInt(W12 * 3)));
    return 0;
}
"""
        _, r, _ = compile_and_run_py(c_sizeof, td, "t_sizeof.c", stage0_san=stage0_san)
        assert r.returncode == 0 and r.stderr == b"", r.stderr.decode()
        out = r.stdout.decode()
        expected_sizeof = "MAX=64\nu: 1 1 1 2 2 4 4 4 8 8\ns: 1 1 2 2 4 4 4 8 8\nexpr: 2 8\n"
        assert out == expected_sizeof, f"sizeof mismatch:\ngot={out!r}\nexp={expected_sizeof!r}"
        if c23_cc:
            ref = compile_and_run_cc(c23_cc, c_sizeof.replace("MAX=%d", "MAX=64").replace("BITINT_MAXWIDTH", "64"), td, "t_sizeof_ref.c")
            assert out == ref, f"sizeof vs clang mismatch:\npy={out!r}\nclang={ref!r}"
        print("   sizeof (u/s, N=1..64, macro expr, BITINT_MAXWIDTH) ok")

        # 2. Unsigned _BitInt(30) underflow, _BitInt(1) wrap, ops
        c_uops = r"""
int main() {
    unsigned _BitInt(30) x = 0;
    x--;
    unsigned _BitInt(30) y = x;
    x++;
    unsigned _BitInt(1) u = 3;
    unsigned _BitInt(1) u0 = u + u;
    unsigned _BitInt(1) u1 = ~u;
    unsigned _BitInt(1) u2 = -u;
    unsigned _BitInt(1) u3 = u;
    u3--;
    u3--;
    unsigned _BitInt(5) f = 20;
    unsigned _BitInt(5) g = 25;
    printf("%d %d %d %d %d %d %d\n", (int)y, (int)x, (int)u, (int)u0, (int)u1, (int)u2, (int)u3);
    printf("%d %d %d %d %d %d\n",
        (int)(f + g), (int)(f - g), (int)(f * g),
        (int)(f << 2), (int)(f >> 2), (int)(~f));
    printf("%d %d %d %d\n",
        (int)(g / f), (int)(g % f), (int)(f & g), (int)(f | g));
    return 0;
}
"""
        _, r, _ = compile_and_run_py(c_uops, td, "t_uops.c", stage0_san=stage0_san)
        assert r.returncode == 0 and r.stderr == b"", r.stderr.decode()
        out = r.stdout.decode()
        exp_uops = "1073741823 0 1 0 0 1 1\n13 27 20 16 5 11\n1 5 16 29\n"
        assert out == exp_uops, f"uops mismatch:\ngot={out!r}\nexp={exp_uops!r}"
        if c23_cc:
            ref = compile_and_run_cc(c23_cc, c_uops, td, "t_uops_ref.c")
            assert out == ref, f"uops vs clang:\npy={out!r}\nclang={ref!r}"
        print("   unsigned _BitInt(30)/(1)/(5) wrap & ops == clang ok")

        # 3. Invalid widths -> compile errors
        bad_cases = [
            ("bad_s1.c", "int main() { _BitInt(1) x = 0; return 0; }\n"),
            ("bad_ss1.c", "int main() { signed _BitInt(1) x = 0; return 0; }\n"),
            ("bad_s0.c", "int main() { _BitInt(0) x = 0; return 0; }\n"),
            ("bad_u0.c", "int main() { unsigned _BitInt(0) x = 0; return 0; }\n"),
            ("bad_s65.c", "int main() { _BitInt(65) x = 0; return 0; }\n"),
            ("bad_u65.c", "int main() { unsigned _BitInt(65) x = 0; return 0; }\n"),
            ("bad_neg.c", "int main() { _BitInt(-4) x = 0; return 0; }\n"),
        ]
        for bname, bsrc in bad_cases:
            cp = subprocess.run(
                [sys.executable, STAGE1, "--src", bname],
                input=bsrc, capture_output=True, text=True,
            )
            assert cp.returncode != 0, f"{bname}: expected compile error, got rc=0"
            if stage0_san:
                cs = subprocess.run([stage0_san, "--src", bname],
                                    input=bsrc, capture_output=True, text=True)
                assert cs.returncode != 0, f"{bname}: stage0_san expected compile error"
        print("   invalid _BitInt widths (N=1 signed, N=0, N=65, N=-4) compile errors ok")

        # 4. No integer promotions on _BitInt vs unsigned char promotion
        c_promo = r"""
int main() {
    unsigned _BitInt(8) a = 200;
    unsigned _BitInt(8) b = 100;
    unsigned char arr[2];
    arr[0] = 200;
    arr[1] = 100;
    printf("%d %d %d %d\n",
        (int)(a + b), (int)sizeof(a + b),
        (int)(arr[0] + arr[1]), (int)sizeof(arr[0] + arr[1]));
    return 0;
}
"""
        _, r, _ = compile_and_run_py(c_promo, td, "t_promo.c", stage0_san=stage0_san)
        assert r.returncode == 0 and r.stderr == b"", r.stderr.decode()
        out = r.stdout.decode()
        assert out == "44 1 300 4\n", f"promo mismatch: {out!r}"
        if c23_cc:
            ref = compile_and_run_cc(c23_cc, c_promo, td, "t_promo_ref.c")
            assert out == ref, f"promo vs clang:\npy={out!r}\nclang={ref!r}"
        print("   no integer promotions on _BitInt(8) vs unsigned char == clang ok")

        # 5. Mixed expression types (usual arithmetic conversions) == clang
        c_mixed = r"""
int main() {
    unsigned _BitInt(32) u32 = 1;
    unsigned _BitInt(8) u8 = 200;
    _BitInt(40) s40 = -1;
    _BitInt(32) s32 = -1;
    unsigned _BitInt(12) u12 = 1;
    _BitInt(12) s12 = -1;
    _BitInt(20) s20 = -1;
    int i = -1;
    unsigned int ui_arr[1];
    ui_arr[0] = 1;
    printf("sz: %d %d %d %d %d %d %d\n",
        (int)sizeof(u32 + i),
        (int)sizeof(u8 + i),
        (int)sizeof(s40 + i),
        (int)sizeof(s40 + ui_arr[0]),
        (int)sizeof(s32 + ui_arr[0]),
        (int)sizeof(u12 + s12),
        (int)sizeof(s20 + u12));
    printf("val: %u %d %d %d %u %d %d\n",
        (unsigned int)(u32 + i),
        (int)(u8 + i),
        (int)(s40 + i),
        (int)(s40 < ui_arr[0]),
        (unsigned int)(s32 < ui_arr[0]),
        (int)(u12 + s12),
        (int)(s20 < u12));
    printf("cmp: %d %d %d\n",
        (int)(i < u32),
        (int)(s12 < u12),
        (int)(i < u8));
    return 0;
}
"""
        # Mixed comparisons produce warnings without --Werror, so don't assert stderr == b""
        _, r, _ = compile_and_run_py(c_mixed, td, "t_mixed.c",
                                     check_stderr_empty=False, stage0_san=stage0_san)
        assert r.returncode == 0 and r.stderr == b"", r.stderr.decode()
        out = r.stdout.decode()
        exp_mixed = "sz: 4 4 8 8 4 2 4\nval: 0 199 -2 1 0 0 1\ncmp: 0 0 1\n"
        assert out == exp_mixed, f"mixed mismatch:\ngot={out!r}\nexp={exp_mixed!r}"
        if c23_cc:
            ref = compile_and_run_cc(c23_cc, c_mixed, td, "t_mixed_ref.c")
            assert out == ref, f"mixed vs clang:\npy={out!r}\nclang={ref!r}"
        print("   mixed _BitInt / standard usual arithmetic conversions == clang ok")

        # 6. Signed narrowing (assign, cast, param, return)
        c_narrow = r"""
_BitInt(12) pass_s12(_BitInt(12) x) { return x; }
_BitInt(5) ret_s5(int x) { return x; }
int main() {
    _BitInt(12) s = 5000;
    _BitInt(12) t = -5000;
    _BitInt(12) edge1 = 2047;
    _BitInt(12) edge2 = 2048;
    _BitInt(12) edge3 = 4095;
    printf("%d %d %d %d %d\n", (int)s, (int)t, (int)edge1, (int)edge2, (int)edge3);
    printf("%d %d %d %d\n",
        (int)((_BitInt(5))31), (int)((_BitInt(5))16),
        (int)((_BitInt(5))15), (int)((_BitInt(5))-17));
    printf("%d %d\n", (int)pass_s12(5000), (int)ret_s5(31));
    return 0;
}
"""
        _, r, _ = compile_and_run_py(c_narrow, td, "t_narrow.c", stage0_san=stage0_san)
        assert r.returncode == 0 and r.stderr == b"", r.stderr.decode()
        out = r.stdout.decode()
        exp_narrow = "904 -904 2047 -2048 -1\n-1 -16 15 15\n904 -1\n"
        assert out == exp_narrow, f"narrow mismatch:\ngot={out!r}\nexp={exp_narrow!r}"
        if c23_cc:
            ref = compile_and_run_cc(c23_cc, c_narrow, td, "t_narrow_ref.c")
            assert out == ref, f"narrow vs clang:\npy={out!r}\nclang={ref!r}"
        print("   signed narrowing (_BitInt(12), _BitInt(5), params, return) == clang ok")

        # 7. Arrays, pointers, params, return, globals, 64-bit, wb/uwb literals, memoryview fmt
        c_mem = r"""
unsigned _BitInt(12) g_u12 = 5000;
_BitInt(40) g_s40 = 10000000000wb;
unsigned _BitInt(64) g_u64 = 0x123456789abcdef0uwb;

unsigned _BitInt(12) sum_u12(unsigned _BitInt(12) *p, int n) {
    unsigned _BitInt(12) acc = 0;
    int i = 0;
    while (i < n) {
        acc = acc + p[i];
        i = i + 1;
    }
    return acc;
}

int main() {
    unsigned _BitInt(12) a[4];
    a[0] = 5000;
    a[1] = 4095;
    a[2] = 1;
    a[3] = 100;
    _BitInt(30) b[2];
    b[0] = -100;
    b[1] = 536870911;
    unsigned _BitInt(64) *p64 = (unsigned _BitInt(64) *)malloc(2 * sizeof(unsigned _BitInt(64)));
    p64[0] = g_u64;
    p64[1] = ~((unsigned _BitInt(64))0);
    unsigned _BitInt(32) hi0 = (unsigned _BitInt(32))(p64[0] >> 32);
    unsigned _BitInt(32) lo0 = (unsigned _BitInt(32))p64[0];
    unsigned _BitInt(32) hi1 = (unsigned _BitInt(32))(p64[1] >> 32);
    unsigned _BitInt(32) lo1 = (unsigned _BitInt(32))p64[1];
    unsigned _BitInt(32) s40_hi = (unsigned _BitInt(32))(g_s40 >> 32);
    unsigned _BitInt(32) s40_lo = (unsigned _BitInt(32))g_s40;
    printf("g12=%d a=%d %d %d %d sum=%d\n",
        (int)g_u12, (int)a[0], (int)a[1], (int)a[2], (int)a[3], (int)sum_u12(a, 4));
    printf("b=%d %d sz=%d %d\n", (int)b[0], (int)b[1], (int)sizeof(a), (int)sizeof(b));
    printf("u64=%x:%x %x:%x s40=%x:%x\n",
        (unsigned int)hi0, (unsigned int)lo0,
        (unsigned int)hi1, (unsigned int)lo1,
        (unsigned int)s40_hi, (unsigned int)s40_lo);
    free(p64);
    return 0;
}
"""
        _, r, py_mem = compile_and_run_py(c_mem, td, "t_mem.c", stage0_san=stage0_san)
        assert r.returncode == 0 and r.stderr == b"", r.stderr.decode()
        out = r.stdout.decode()
        exp_mem = "g12=904 a=904 4095 1 100 sum=1004\nb=-100 536870911 sz=8 8\nu64=12345678:9abcdef0 ffffffff:ffffffff s40=2:540be400\n"
        assert out == exp_mem, f"mem mismatch:\ngot={out!r}\nexp={exp_mem!r}"
        # Check typed memory accessors: _wH/_rH for u12, _wi/_ri for s30, _wQ/_rQ for u64
        assert "_salloc(8, _stk)" in py_mem and "_wH(" in py_mem, "expected _wH backing for unsigned _BitInt(12) a[4]"
        assert "_wi(" in py_mem, "expected _wi backing for _BitInt(30) b[2]"
        assert "_malloc(" in py_mem and "_wQ(" in py_mem, "expected _wQ backing for unsigned _BitInt(64)*"
        if c23_cc:
            ref = compile_and_run_cc(c23_cc, c_mem, td, "t_mem_ref.c")
            assert out == ref, f"mem vs clang:\npy={out!r}\nclang={ref!r}"
        print("   arrays ('H'/_I32/'Q'), pointers, params, return, globals, 64-bit, wb/uwb == clang ok")

        # 8. --trap on _BitInt: traps signed overflow & shift >= N; does NOT trap unsigned wrap
        trap_cases = [
            ("trap_s12_add.c",
             "int main() { _BitInt(12) a = 2047; _BitInt(12) b = a + (_BitInt(12))1; printf(\"%d\\n\", (int)b); return 0; }\n",
             "signed integer overflow"),
            ("trap_s12_sub.c",
             "int main() { _BitInt(12) a = -2048; _BitInt(12) b = a - (_BitInt(12))1; printf(\"%d\\n\", (int)b); return 0; }\n",
             "signed integer overflow"),
            ("trap_s16_shl.c",
             "int main() { _BitInt(16) a = 1; _BitInt(16) s = 16; _BitInt(16) b = a << s; printf(\"%d\\n\", (int)b); return 0; }\n",
             "shift exponent out of range"),
            ("trap_s16_shr.c",
             "int main() { _BitInt(16) a = 100; _BitInt(16) s = 16; _BitInt(16) b = a >> s; printf(\"%d\\n\", (int)b); return 0; }\n",
             "shift exponent out of range"),
        ]
        for tname, tsrc, needle in trap_cases:
            _, r_t, _ = compile_and_run_py(tsrc, td, tname, flags=["--trap"], stage0_san=stage0_san)
            assert r_t.returncode == 1, f"{tname}: expected trap rc=1, got {r_t.returncode}"
            assert needle in r_t.stderr.decode(), f"{tname}: missing {needle!r} in:\n{r_t.stderr.decode()}"

        # Unsigned wrap must NOT trap under --trap
        c_utrap_ok = r"""
int main() {
    unsigned _BitInt(12) u = 4095;
    u = u + (unsigned _BitInt(12))1;
    u--;
    unsigned _BitInt(30) v = 0;
    v--;
    _BitInt(12) narrow = 5000;
    printf("%d %d %d\n", (int)u, (int)v, (int)narrow);
    return 0;
}
"""
        _, r_uok, _ = compile_and_run_py(c_utrap_ok, td, "t_utrap_ok.c", flags=["--trap"], stage0_san=stage0_san)
        assert r_uok.returncode == 0 and r_uok.stderr == b"", r_uok.stderr.decode()
        assert r_uok.stdout.decode() == "4095 1073741823 904\n", r_uok.stdout.decode()
        print("   --trap on _BitInt (s12 overflow, s16 shift>=16, unsigned wrap ok) ok")

        # 9. FNV-1a and CRC32 on unsigned _BitInt(32) over 1 MB == gcc on unsigned int
        c_hash_body = r"""
int main() {
    int N = 1048576;
    unsigned char *buf = (unsigned char *)malloc(N);
    U32 seed = 123456789u;
    int i = 0;
    while (i < N) {
        seed = seed * 1664525u + 1013904223u;
        buf[i] = (unsigned char)(seed >> 24);
        i = i + 1;
    }
    /* FNV-1a 32-bit */
    U32 fnv = 2166136261u;
    i = 0;
    while (i < N) {
        fnv = fnv ^ (U32)buf[i];
        fnv = fnv * 16777619u;
        i = i + 1;
    }
    /* CRC32 (IEEE 802.3, table-driven) */
    U32 *tbl = (U32 *)malloc(256 * 4);
    int k = 0;
    while (k < 256) {
        U32 c = (U32)k;
        int b = 0;
        while (b < 8) {
            if (c & 1u) c = (c >> 1) ^ 0xedb88320u;
            else c = c >> 1;
            b = b + 1;
        }
        tbl[k] = c;
        k = k + 1;
    }
    U32 crc = 0xffffffffu;
    i = 0;
    while (i < N) {
        crc = tbl[(crc ^ (U32)buf[i]) & 255u] ^ (crc >> 8);
        i = i + 1;
    }
    crc = crc ^ 0xffffffffu;
    printf("%x %x\n", (unsigned int)fnv, (unsigned int)crc);
    free(tbl);
    free(buf);
    return 0;
}
"""
        c_hash_gcc = "#define U32 unsigned int\n" + c_hash_body
        c_hash_bi = "#define U32 unsigned _BitInt(32)\n" + c_hash_body
        ref_hash = compile_and_run_cc(gcc_cc, c_hash_gcc, td, "t_hash_gcc.c")
        _, r_hash, _ = compile_and_run_py(c_hash_bi, td, "t_hash_bi.c", stage0_san=stage0_san)
        assert r_hash.returncode == 0 and r_hash.stderr == b"", r_hash.stderr.decode()
        out_hash = r_hash.stdout.decode()
        assert out_hash == ref_hash, f"1MB hash mismatch:\npy ={out_hash!r}\ngcc={ref_hash!r}"
        print(f"   1 MB FNV-1a & CRC32 on unsigned _BitInt(32) == gcc ({out_hash.strip()}) ok")

        # 10. Two closed bugs == gcc
        c_bugs = r"""
unsigned int f_u32(int a) { return a; }
unsigned char g_u8(int a) { return a; }
short h_s16(int a) { return a; }

int main() {
    /* Bug 1: return type conversion */
    printf("ret: %u %d %d\n", f_u32(-1) >> 28, (int)g_u8(300), (int)h_s16(70000));
    /* Bug 2: out-of-range store to narrow memory wraps without crashing */
    unsigned char b[2]; b[0] = 300; b[1] = -1;
    unsigned int h[2]; h[0] = -1; h[1] = -2;
    unsigned short us[2]; us[0] = -1; us[1] = 70000;
    short ss[2]; ss[0] = 70000; ss[1] = -70000;
    char cc[2]; cc[0] = 200; cc[1] = -200;
    printf("mem: %d %d %u %u %d %d %d %d %d %d\n",
        (int)b[0], (int)b[1], h[0], h[1],
        (int)us[0], (int)us[1], (int)ss[0], (int)ss[1],
        (int)cc[0], (int)cc[1]);
    return 0;
}
"""
        ref_bugs = compile_and_run_cc(gcc_cc, c_bugs, td, "t_bugs_gcc.c")
        _, r_bugs, _ = compile_and_run_py(c_bugs, td, "t_bugs.c", stage0_san=stage0_san)
        assert r_bugs.returncode == 0 and r_bugs.stderr == b"", r_bugs.stderr.decode()
        out_bugs = r_bugs.stdout.decode()
        assert out_bugs == ref_bugs, f"bugs mismatch:\npy ={out_bugs!r}\ngcc={ref_bugs!r}"
        print("   Bug #1 (return type wrap) & Bug #2 (narrow memory store wrap) == gcc ok")

        # 11. Mixed signed/unsigned comparison warning, --Werror, nonneg suppression, unsigned index no _neg
        c_warn = r"""
int main() {
    int a = -1;
    unsigned _BitInt(32) u = 1;
    printf("%d\n", a < u);
    return 0;
}
"""
        cp_w, r_w, _ = compile_and_run_py(c_warn, td, "t_warn.c", check_stderr_empty=False)
        assert "warning: comparison of integers of different signs" in cp_w.stderr.decode(), cp_w.stderr.decode()
        assert r_w.stdout.decode() == "0\n", r_w.stdout.decode()
        cp_we = subprocess.run(
            [sys.executable, STAGE1, "--Werror", "--src", "t_warn.c"],
            input=c_warn, capture_output=True, text=True,
        )
        assert cp_we.returncode != 0, "expected --Werror to turn sign-compare warning into error"

        c_nowarn = r"""
int main() {
    int arr[4];
    unsigned _BitInt(8) idx = 0;
    int i = 0;
    while (i < (unsigned _BitInt(8))4) {
        arr[idx] = i;
        idx++;
        i = i + 1;
    }
    printf("%d %d %d\n", 0 < idx, 5 < idx, arr[idx - (unsigned _BitInt(8))1]);
    return 0;
}
"""
        _, r_nw, py_nw = compile_and_run_py(c_nowarn, td, "t_nowarn.c", stage0_san=stage0_san)
        assert r_nw.returncode == 0 and r_nw.stderr == b"", r_nw.stderr.decode()
        assert r_nw.stdout.decode() == "1 0 3\n", r_nw.stdout.decode()
        assert "_neg(arr" not in py_nw, f"unsigned _BitInt index must not emit _neg:\n{py_nw}"
        print("   sign-compare warning + --Werror + nonneg suppression + unsigned index (no _neg) ok")

        # 12. Compound assignments (+=, -=, *=, <<=) and prefix ++/-- on _BitInt
        c_comp = r"""
int main() {
    unsigned _BitInt(10) a = 1000; a += 50;
    unsigned _BitInt(10) b = 10; b -= 20;
    unsigned _BitInt(10) c = 300; c *= 5;
    unsigned _BitInt(10) d = 100; d <<= 4;
    unsigned _BitInt(10) e = 0; unsigned _BitInt(10) e2 = --e;
    unsigned _BitInt(10) f = 1023; unsigned _BitInt(10) f2 = ++f;
    _BitInt(8) s = 120; s += 20;
    printf("%d %d %d %d %d %d %d %d %d\n",
        (int)a, (int)b, (int)c, (int)d, (int)e, (int)e2, (int)f, (int)f2, (int)s);
    return 0;
}
"""
        _, r_c, _ = compile_and_run_py(c_comp, td, "t_comp.c", stage0_san=stage0_san)
        assert r_c.returncode == 0 and r_c.stderr == b"", r_c.stderr.decode()
        out_c = r_c.stdout.decode()
        assert out_c == "26 1014 476 576 1023 1023 0 0 -116\n", out_c
        if c23_cc:
            ref_c = compile_and_run_cc(c23_cc, c_comp, td, "t_comp_ref.c")
            assert out_c == ref_c, f"comp vs clang:\npy={out_c!r}\nclang={ref_c!r}"
        print("   compound assignments (+=, -=, *=, <<=) & prefix ++/-- == clang ok")

    print("ALL BITINT TESTS PASSED!")


if __name__ == "__main__":
    main()
