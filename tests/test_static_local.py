#!/usr/bin/env python3
"""v8.20 tests: static local variables (module globals _S<uid>_<name>, const-only
initializers, static local arrays, &static lifetime, block-scoped static shadowing,
static inline with static local, --compact tree-shaking, and stage0 ASan+UBSan)."""
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC_PY = os.path.join(ROOT, "otcc_py.py")
OTCC_C = os.path.join(ROOT, "otcc_py.c")
SL1_C = os.path.join(ROOT, "tests", "sl1.c")


def compile_and_run_py(c_src, flags):
    r = subprocess.run(
        [sys.executable, OTCC_PY] + flags,
        input=c_src, text=True, capture_output=True
    )
    assert r.returncode == 0, f"otcc_py failed ({flags}):\n{r.stderr}"
    env = os.environ.copy()
    env["OTCC_LSAN"] = "0"
    rr = subprocess.run(
        [sys.executable, "-c", r.stdout],
        input="", text=True, capture_output=True, env=env
    )
    assert rr.returncode == 0, f"python failed ({flags}):\n{rr.stderr}\n{rr.stdout[:300]}"
    return r.stdout, rr.stdout


def compile_and_run_gcc(c_src, td, name):
    cp = os.path.join(td, name + ".c")
    bp = os.path.join(td, name + ".bin")
    open(cp, "w").write(c_src)
    subprocess.run(["gcc", "-O2", "-w", cp, "-o", bp], input=b"", check=True)
    rr = subprocess.run([bp], input="", text=True, capture_output=True, check=True)
    return rr.stdout


def main():
    sl1_src = open(SL1_C).read()
    exp_sl1 = "13 3\n55 6765\n4\n102 202\n"

    with tempfile.TemporaryDirectory() as td:
        # 1. sl1.c == gcc across default, --no-inline, --trap, --compact
        if shutil.which("gcc"):
            gcc_out = compile_and_run_gcc(sl1_src, td, "sl1")
            assert gcc_out == exp_sl1, f"gcc sl1 mismatch: {gcc_out!r}"
        for flags in ([], ["--no-inline"], ["--trap"], ["--compact"]):
            _, out = compile_and_run_py(sl1_src, flags)
            assert out == exp_sl1, f"sl1 mismatch ({flags}): {out!r} != {exp_sl1!r}"
        print("   sl1.c (default / --no-inline / --trap / --compact) == gcc ok")

        # 2. Advanced cases: block-scoped static with same name, &static lifetime across return,
        #    const expr initializers (-5, 2+3*4, sizeof(int)), string ptr, dead function in --compact
        c_adv = r'''
#include <stdio.h>

int dead_fn(void) {
    static int dead_var = 999;
    dead_var = dead_var + 1;
    return dead_var;
}

int blk(int which) {
    if (which == 0) {
        static int x = 10;
        x = x + 1;
        return x;
    } else {
        static int x = 200;
        x = x + 5;
        return x;
    }
}

int *get_counter_ptr(void) {
    static int c = -5;
    return &c;
}

int const_inits(void) {
    static int a = 2 + 3 * 4;
    static int b = sizeof(int);
    static char *s = "ok";
    a = a + 1;
    return a + b + (s[0] == 'o');
}

int main(void) {
    int a1 = blk(0); int b1 = blk(1); int a2 = blk(0); int b2 = blk(1);
    printf("%d %d %d %d\n", a1, b1, a2, b2);
    int *p = get_counter_ptr();
    *p = *p + 10;
    printf("%d\n", *get_counter_ptr());
    int c1 = const_inits(); int c2 = const_inits();
    printf("%d %d\n", c1, c2);
    return 0;
}
'''
        ref_adv = compile_and_run_gcc(c_adv, td, "sl_adv") if shutil.which("gcc") else "11 205 12 210\n5\n20 21\n"
        for flags in ([], ["--no-inline"], ["--trap"], ["--compact"]):
            py_code, out = compile_and_run_py(c_adv, flags)
            assert out == ref_adv, f"sl_adv mismatch ({flags}): {out!r} != {ref_adv!r}"
            if flags == ["--compact"]:
                assert "dead_var" not in py_code, "expected dead_fn static local to be tree-shaken in --compact"
        print("   block static, &static lifetime, const exprs, --compact tree-shaking == gcc ok")

        # 3. Non-constant initializers must be rejected at compile time
        for bad_name, bad_c in [
            ("call", "int f(){return 1;} int main(){ static int n = f(); return n; }\n"),
            ("var", "int main(){ int x = 5; static int n = x; return n; }\n"),
            ("expr_var", "int main(){ int x = 5; static int n = x + 1; return n; }\n"),
        ]:
            r = subprocess.run(
                [sys.executable, OTCC_PY],
                input=bad_c, text=True, capture_output=True
            )
            assert r.returncode != 0, f"Expected compile error for non-const static init ({bad_name})"
            assert "not constant" in r.stderr, f"Expected 'not constant' diagnostic, got: {r.stderr}"
        print("   non-constant static local initializers rejected with compile error ok")

        # 4. stage0 ASan+UBSan check
        if shutil.which("gcc"):
            san = os.path.join(td, "stage0_san")
            r = subprocess.run(
                ["gcc", "-O1", "-g", "-Wall", "-Wextra", "-fsanitize=address,undefined",
                 "-fno-sanitize-recover=all", OTCC_C, "-o", san],
                input=b"", capture_output=True
            )
            if r.returncode == 0:
                for nm, src in (("sl1", sl1_src), ("sl_adv", c_adv)):
                    rr = subprocess.run([san], input=src, text=True, capture_output=True)
                    assert rr.returncode == 0, f"stage0_san failed on {nm}:\n{rr.stderr}"
                print("   stage0 ASan+UBSan on static-local suites: 0 errors, 0 leaks ok")

    print("ALL STATIC-LOCAL TESTS PASSED!")


if __name__ == "__main__":
    main()
