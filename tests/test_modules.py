#!/usr/bin/env python3
"""Verify v6 modular build: shared otcc_rt.py, #include, extern globals, argc/argv, cross-module ASan."""
import os, subprocess, sys, tempfile

ROOT = os.getcwd()
STAGE1 = os.path.join(ROOT, "otcc_py.py")

MOD_H = """#define MOD_MAGIC 77
extern int g_counter;
extern unsigned char *g_alias;
int *make_and_fill(int n, int base);
void bump_counter(int delta);
int read_alias0();
"""

MOD_C = """#include <stdlib.h>
#include "mod_a.h"

int g_counter = 10;
unsigned char *g_alias;

int *make_and_fill(int n, int base) {
    int *p = malloc(n * sizeof(int));
    int i = 0;
    while (i < n) {
        p[i] = base + i;
        i++;
    }
    g_alias = (unsigned char *)p;
    return p;
}

void bump_counter(int delta) {
    g_counter += delta;
}

int read_alias0() {
    return g_alias[0];
}
"""

MAIN_C = """#include <stdio.h>
#include <stdlib.h>
#include "mod_a.h"

int main(int argc, char **argv) {
    int argv_val = 0;
    if (argc >= 3 && argv[1][0] == '-' && argv[1][1] == 'a') {
        argv_val = atoi(argv[2]);
    }
    int *p = make_and_fill(4, 0x12345600);
    bump_counter(5);
    g_counter += 7;
    bump_counter(3);
    int a0 = read_alias0();
    g_alias[0] = 99;
    printf("magic=%d arg=%d cnt=%d p0=%d a0=%d a0_after=%d\\n",
           MOD_MAGIC, argv_val, g_counter, p[0], a0, read_alias0());
    free(p);
    return 0;
}
"""

UAF_C = """#include <stdlib.h>
#include "mod_a.h"
int main() {
    int *p = make_and_fill(4, 100);
    free(p);
    return read_alias0();
}
"""

with tempfile.TemporaryDirectory() as td:
    open(os.path.join(td, "mod_a.h"), "w").write(MOD_H)
    open(os.path.join(td, "mod_a.c"), "w").write(MOD_C)
    open(os.path.join(td, "main_mod.c"), "w").write(MAIN_C)
    open(os.path.join(td, "main_uaf.c"), "w").write(UAF_C)

    # 1. Reference gcc -O2 build
    subprocess.run(["gcc", "-O2", "-Wall", "-Wextra", "mod_a.c", "main_mod.c", "-o", "test_mod_gcc"],
                   cwd=td, check=True)
    ref_out = subprocess.run([os.path.join(td, "test_mod_gcc"), "-a", "12"],
                             cwd=td, capture_output=True, check=True).stdout

    # 2. Modular otcc_py v6 build sharing otcc_rt.py
    rt = subprocess.run([sys.executable, STAGE1, "--emit-rt", "--asan"], cwd=td, capture_output=True, check=True).stdout
    open(os.path.join(td, "otcc_rt.py"), "wb").write(rt)
    mod_py = subprocess.run([sys.executable, STAGE1, "--asan", "--mod", "mod_a"],
                            input=MOD_C.encode(), cwd=td, capture_output=True, check=True).stdout
    open(os.path.join(td, "mod_a.py"), "wb").write(mod_py)
    main_py = subprocess.run([sys.executable, STAGE1, "--use-rt", "--asan"],
                             input=MAIN_C.encode(), cwd=td, capture_output=True, check=True).stdout
    open(os.path.join(td, "main_mod.py"), "wb").write(main_py)

    r = subprocess.run([sys.executable, "main_mod.py", "-a", "12"], cwd=td, capture_output=True, check=True)
    assert r.stdout == ref_out, f"Output mismatch: {r.stdout!r} != {ref_out!r}"
    assert r.stderr == b"", f"Unexpected stderr/leaks: {r.stderr!r}"

    # 3. Cross-module UAF caught via shared otcc_rt._LIVE
    uaf_py = subprocess.run([sys.executable, STAGE1, "--use-rt", "--asan"],
                            input=UAF_C.encode(), cwd=td, capture_output=True, check=True).stdout
    open(os.path.join(td, "main_uaf.py"), "wb").write(uaf_py)
    r_uaf = subprocess.run([sys.executable, "main_uaf.py"], cwd=td, capture_output=True)
    assert r_uaf.returncode != 0 and b"released memoryview" in r_uaf.stderr, r_uaf.stderr

print("   modular build + extern globals + argc/argv + cross-module ASan ok")
