#!/usr/bin/env python3
"""Verify unaligned reads/writes of all C widths (char..double) across all phase offsets + heap grow + modular + compact vs gcc."""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")

C_SRC = r"""
#include <stdio.h>
#include <stdlib.h>

static void dump_bytes(unsigned char *b, int n) {
    int i;
    for (i = 0; i < n; i++) printf("%02x", (int)b[i]);
    printf("\n");
}

int main(void) {
    unsigned char buf[64];
    int i, off;
    for (i = 0; i < 64; i++) buf[i] = 0;

    /* 1. signed/unsigned char at every offset 0..7 */
    for (off = 0; off < 8; off++) {
        signed char *ps = (signed char *)(buf + off);
        unsigned char *pu = (unsigned char *)(buf + off);
        *ps = (signed char)(-100 + off * 7);
        printf("c%d:%d:%u\n", off, (int)*ps, (unsigned int)*pu);
    }

    /* 2. signed/unsigned short at offsets 0, 1 */
    for (off = 0; off < 2; off++) {
        short *ps = (short *)(buf + 8 + off);
        unsigned short *pu = (unsigned short *)(buf + 8 + off);
        ps[0] = (short)(-12345 + off * 111);
        ps[1] = (short)(23456 - off * 222);
        printf("h%d:%d:%d:%u:%u\n", off, (int)ps[0], (int)ps[1], (unsigned int)pu[0], (unsigned int)pu[1]);
    }

    /* 3. signed/unsigned int at offsets 0..3 */
    for (off = 0; off < 4; off++) {
        int *pi = (int *)(buf + 16 + off);
        unsigned int *pu = (unsigned int *)(buf + 16 + off);
        pi[0] = -0x12345678 + off * 1001;
        pi[1] = 0x76543210 - off * 2003;
        printf("i%d:%d:%d:%u:%u\n", off, pi[0], pi[1], pu[0], pu[1]);
    }

    /* 4. signed/unsigned long (64-bit) at offsets 0..7 */
    for (off = 0; off < 8; off++) {
        long *pq = (long *)(buf + 32 + off);
        unsigned long *pQ = (unsigned long *)(buf + 32 + off);
        pq[0] = -123456789012345L + (long)off * 99991L;
        pq[1] = 987654321098765L - (long)off * 77773L;
        printf("q%d:%ld:%ld:%lu:%lu\n", off, pq[0], pq[1], pQ[0], pQ[1]);
    }

    /* 5. float at offsets 0..3 */
    for (off = 0; off < 4; off++) {
        float *pf = (float *)(buf + 16 + off);
        pf[0] = 3.25f + (float)off * 0.5f;
        pf[1] = -7.125f - (float)off * 0.25f;
        printf("f%d:%.4f:%.4f\n", off, (double)pf[0], (double)pf[1]);
    }

    /* 6. double at offsets 0..7 */
    for (off = 0; off < 8; off++) {
        double *pd = (double *)(buf + 32 + off);
        pd[0] = 123456.7890125 + (double)off * 0.125;
        pd[1] = -98765.432109375 - (double)off * 0.0625;
        printf("d%d:%.9f:%.9f\n", off, pd[0], pd[1]);
    }

    /* 7. Heap growth (_grow -> view rebuild) preserving unaligned values */
    unsigned char *h = (unsigned char *)malloc(128);
    int *hi = (int *)(h + 3);
    long *hq = (long *)(h + 13);
    double *hd = (double *)(h + 29);
    hi[0] = -0x23456789;
    hq[0] = 0x1122334455667788L;
    hd[0] = -42.625;
    unsigned char *big = (unsigned char *)malloc(2 * 1024 * 1024);
    big[0] = 1;
    big[2 * 1024 * 1024 - 1] = 2;
    printf("grow:%d:%ld:%.3f:%d:%d\n", hi[0], hq[0], hd[0], (int)big[0], (int)big[2 * 1024 * 1024 - 1]);
    dump_bytes(h + 3, 4);
    free(big);
    free(h);
    return 0;
}
"""


def main():
    with tempfile.TemporaryDirectory() as td:
        c_path = os.path.join(td, "unaligned.c")
        gcc_bin = os.path.join(td, "unaligned_gcc")
        with open(c_path, "w", encoding="utf-8") as f:
            f.write(C_SRC)
        subprocess.run(["gcc", "-O2", "-fno-strict-aliasing", c_path, "-o", gcc_bin], check=True)
        gcc_out = subprocess.run([gcc_bin], capture_output=True, check=True).stdout

        for label, flags in [
            ("default", []),
            ("no-inline", ["--no-inline"]),
            ("compact", ["--compact"]),
        ]:
            py_bytes = subprocess.run(
                [sys.executable, OTCC] + flags,
                input=C_SRC.encode("utf-8"),
                capture_output=True,
                check=True,
            ).stdout
            py_path = os.path.join(td, f"unaligned_{label}.py")
            with open(py_path, "wb") as f:
                f.write(py_bytes)
            r = subprocess.run([sys.executable, py_path], capture_output=True, check=True)
            assert r.stdout == gcc_out, f"{label} mismatch:\ngcc={gcc_out!r}\npy={r.stdout!r}"
            assert r.stderr == b"", f"{label} stderr: {r.stderr!r}"

        # Modular build (--emit-rt + --use-rt) verifies in-place view rebuild across modules
        mdir = os.path.join(td, "mod")
        os.makedirs(mdir)
        rt = subprocess.run([sys.executable, OTCC, "--emit-rt"], capture_output=True, check=True).stdout
        with open(os.path.join(mdir, "otcc_rt.py"), "wb") as f:
            f.write(rt)
        mpy = subprocess.run(
            [sys.executable, OTCC, "--use-rt"],
            input=C_SRC.encode("utf-8"),
            capture_output=True,
            check=True,
        ).stdout
        mpath = os.path.join(mdir, "main.py")
        with open(mpath, "wb") as f:
            f.write(mpy)
        rm = subprocess.run([sys.executable, mpath], cwd=mdir, capture_output=True, check=True)
        assert rm.stdout == gcc_out, f"modular mismatch:\ngcc={gcc_out!r}\npy={rm.stdout!r}"
        assert rm.stderr == b"", f"modular stderr: {rm.stderr!r}"

    print("test_unaligned: char/short/int/long/float/double (all phases + _grow + compact + modular) == gcc OK")


if __name__ == "__main__":
    main()
