#!/usr/bin/env python3
"""LP64 ABI verification for otcc_py vs gcc (fast mode, -fsanitize=address, --compact)."""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")

LP64_C = r"""#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
#include <stddef.h>

#if (1L + 2LL + 3UL + 4ULL) != 10
#error "preprocessor L/LL/UL/ULL failed"
#endif

static long add_l(long a, long b) { return a + b; }
static unsigned long long wrap_ull(unsigned long long a, unsigned long long b) { return a + b; }

int main(void) {
    /* 1. sizeof table (LP64) */
    printf("sz:%d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
           (int)sizeof(char), (int)sizeof(short), (int)sizeof(int),
           (int)sizeof(long), (int)sizeof(unsigned long),
           (int)sizeof(long long), (int)sizeof(unsigned long long),
           (int)sizeof(void *), (int)sizeof(size_t), (int)sizeof(ptrdiff_t),
           (int)sizeof(intptr_t), (int)sizeof(intmax_t),
           (int)sizeof(float), (int)sizeof(double));

    /* 2. Literal typing & suffixes */
    printf("lit:%d %d %d %d %d %d %d %d\n",
           (int)sizeof(2147483647),
           (int)sizeof(2147483648),
           (int)sizeof(0x80000000),
           (int)sizeof(0x100000000),
           (int)sizeof(0xffffffffffffffffULL),
           (int)sizeof(1L),
           (int)sizeof(1LL),
           (int)sizeof(1UL));

    /* 3. Unsigned long / long long wrap & overflow */
    unsigned long ul_max = 0xffffffffffffffffULL;
    unsigned long ul_wrap = ul_max + 1UL;
    unsigned long ul_sub = 0UL - 1UL;
    unsigned long long ull_mul = wrap_ull(0xffffffffffffffffULL, 5ULL) * 3ULL;
    printf("wrap:%lu %lx %llu\n", ul_wrap, ul_sub, ull_mul);

    /* 4. Shifts 32..63 */
    long s1 = 1L << 32;
    long s2 = 1L << 40;
    long s3 = 1L << 62;
    unsigned long u1 = 1UL << 63;
    unsigned long u2 = 0xfedcba9876543210ULL;
    long neg = -1000000000000L;
    printf("sh:%ld %ld %ld %lx %lx %lx %ld %ld\n",
           s1, s2, s3, u1, u2 >> 32, u2 >> 63, neg >> 32, neg >> 62);

    /* 5. Usual arithmetic conversions with long rank */
    int i_big = 2000000000;
    unsigned int ui_max = 0xffffffffu;
    long m1 = i_big + 2000000000L;
    long m2 = ui_max + (-1L);
    unsigned long m3 = (-1) + 0UL;
    int r_sz1 = (int)sizeof(i_big + 1L);
    int r_sz2 = (int)sizeof(ui_max + 1L);
    int r_sz3 = (int)sizeof(i_big + 1UL);
    printf("uac:%ld %ld %lx %d %d %d\n", m1, m2, m3, r_sz1, r_sz2, r_sz3);

    /* 6. int64_t / uint64_t interop + pointer/array stride 8 */
    long arr[4];
    int k;
    for (k = 0; k < 4; k++) arr[k] = 3000000000L * (long)(k + 1);
    long *p = arr;
    int64_t s64 = add_l(p[1], p[3]);
    uint64_t u64 = (unsigned long)arr[2] + 0x100000000ULL;
    printf("arr:%ld %lld %llu\n", (long)(p + 3 - p), (long long)s64, (unsigned long long)u64);

    /* 7. printf formats: %ld %lu %lx %lld %llu %llx %jd %zu */
    long pl = -9223372036854775807L;
    unsigned long pul = 18446744073709551615UL;
    long long pll = -5000000000000LL;
    unsigned long long pull = 0x123456789abcdef0ULL;
    intmax_t pj = 9000000000000000000LL;
    size_t pz = 12345678901234ULL;
    printf("fmt:%ld %lu %lx %lld %llu %llx %jd %zu\n",
           pl, pul, pul, pll, pull, pull, pj, pz);

    /* 8. scanf %lld %llu %ld %lu %llx %d %s */
    long long sc_ll = 0;
    unsigned long long sc_ull = 0;
    long sc_l = 0;
    unsigned long sc_ul = 0;
    unsigned long long sc_hex = 0;
    int sc_i = 0;
    char word[32];
    int nread = scanf("%lld %llu %ld %lu %llx %d %31s",
                      &sc_ll, &sc_ull, &sc_l, &sc_ul, &sc_hex, &sc_i, word);
    printf("sc:%d %lld %llu %ld %lu %llx %d %s\n",
           nread, sc_ll, sc_ull, sc_l, sc_ul, sc_hex, sc_i, word);
    return 0;
}
"""

STDIN_DATA = b"-9223372036854775807 18446744073709551615 5000000000 10000000000 0xdeadbeefcafebabe -42 lp64ok\n"


def main():
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "lp64.c")
        with open(cpath, "w", encoding="utf-8") as f:
            f.write(LP64_C)
        gbin = os.path.join(td, "lp64_gcc")
        subprocess.run(["gcc", "-O2", "-Wall", "-Wextra", cpath, "-o", gbin], check=True)
        g_out = subprocess.run([gbin], input=STDIN_DATA, capture_output=True, check=True).stdout

        for label, flags in [
            ("default", []),
            ("-fsanitize=address", ["-fsanitize=address"]),
            ("--compact", ["--compact"]),
            ("--trap", ["--trap"]),
        ]:
            py_path = os.path.join(td, f"lp64_{label.replace('-', '_')}.py")
            c_res = subprocess.run(
                [sys.executable, OTCC, *flags, cpath, "-o", py_path],
                capture_output=True,
                text=True,
            )
            assert c_res.returncode == 0, f"{label} compile failed: {c_res.stderr}"
            r_res = subprocess.run(
                [sys.executable, py_path],
                input=STDIN_DATA,
                capture_output=True,
            )
            assert r_res.returncode == 0, f"{label} run failed: rc={r_res.returncode} err={r_res.stderr.decode()}"
            assert r_res.stderr == b"", f"{label} unexpected stderr: {r_res.stderr.decode()}"
            assert r_res.stdout == g_out, (
                f"{label} output mismatch:\nGCC:\n{g_out.decode()}\nOTCC:\n{r_res.stdout.decode()}"
            )
    print("test_lp64: ALL OK")


if __name__ == "__main__":
    main()
