"""Unit tests for otcc_py v8.5 codegen: scoped global, ASCII printf, safe for/range, --strip."""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")


def compile_py(c_src, extra_args=None):
    cmd = [sys.executable, OTCC] + (extra_args or [])
    r = subprocess.run(cmd, input=c_src.encode("latin1"), capture_output=True, check=True)
    return r.stdout.decode("utf-8")


def run_vs_gcc(tmp, name, c_src, extra_args=None):
    c_path = os.path.join(tmp, f"{name}.c")
    bin_path = os.path.join(tmp, f"{name}_gcc")
    py_path = os.path.join(tmp, f"{name}.py")
    with open(c_path, "wb") as f:
        f.write(c_src.encode("latin1"))
    subprocess.run(["gcc", "-O2", c_path, "-o", bin_path], check=True)
    gcc_out = subprocess.run([bin_path], capture_output=True, check=True).stdout
    py_code = compile_py(c_src, extra_args)
    with open(py_path, "w") as f:
        f.write(py_code)
    py_out = subprocess.run([sys.executable, py_path], capture_output=True, check=True).stdout
    assert gcc_out == py_out, f"{name}: gcc={gcc_out!r} != py={py_out!r}"
    return py_code


def main():
    with tempfile.TemporaryDirectory() as tmp:
        # 1. Scoped global
        c_glb = """
#include <stdio.h>
int g_ro = 7;
int g_wr = 1;
int g_arr[4];
int read_only(int x) {
    g_arr[0] = x + g_ro;
    return g_arr[0];
}
int write_one(int x) {
    g_wr += x;
    return g_wr + g_ro;
}
int shadow_local(int x) {
    int g_wr = 100;
    g_wr += x;
    return g_wr;
}
int main() {
    int a = read_only(3), b = write_one(5), c = shadow_local(2); printf("%d %d %d %d\\n", a, b, c, g_wr);
    return 0;
}
"""
        py = run_vs_gcc(tmp, "glb", c_glb)
        fn_ro = py[py.index("def read_only("):py.index("def write_one(")]
        fn_wr = py[py.index("def write_one("):py.index("def shadow_local(")]
        fn_sh = py[py.index("def shadow_local("):py.index("def main(")]
        assert "global " not in fn_ro, f"read_only should have no global:\n{fn_ro}"
        assert "    global g_wr\n" in fn_wr, f"write_one should only declare global g_wr:\n{fn_wr}"
        assert "g_ro" not in fn_wr.splitlines()[1], f"write_one should not global g_ro:\n{fn_wr}"
        assert "global " not in fn_sh, f"shadow_local should have no global:\n{fn_sh}"

        # 2. ASCII printf/fprintf + non-ASCII fallback
        c_pf = """
#include <stdio.h>
int main() {
    printf("ok %d\\n", 42);
    fprintf(stderr, "err %d\\n", 1);
    printf("\\xff\\n");
    return 0;
}
"""
        py = run_vs_gcc(tmp, "pf", c_pf)
        assert '_printf("ok %d\\n", 42)' in py, "expected plain ASCII string in _printf"
        assert '_fprintf(stderr, "err %d\\n", 1)' in py, "expected plain ASCII string in _fprintf"
        assert '_str(b"\\xff\\n")' in py, "non-ASCII printf should keep _str(b...)"

        # 3. Minimal parens (Python precedence)
        c_pr = """
#include <stdio.h>
int f(int a, int b, int c) {
    int r1 = a & b == c;
    int r2 = (a & b) == c;
    int r3 = a == b == c;
    return r1 + r2 + r3;
}
int main() { printf("%d\\n", f(3, 1, 1)); return 0; }
"""
        py = run_vs_gcc(tmp, "prec", c_pr)
        assert "r1 = a & (b == c)" in py, f"expected a & (b == c):\n{py}"
        assert "r2 = a & b == c" in py, f"expected a & b == c:\n{py}"
        assert "r3 = (a == b) == c" in py, f"expected (a == b) == c:\n{py}"

        # 4. Safe for loops: range(), while, _f1, and all safety conditions
        c_for = """
#include <stdio.h>
int g_lim;
int get_lim() { g_lim--; return g_lim; }
int f_range(int n) {
    int i, s = 0;
    for (i = 0; i < n; i++) { s += i; }
    return s;
}
int f_live_after(int n) {
    int i, s = 0;
    for (i = 0; i < n; i++) { s += i; }
    return s * 100 + i;
}
int f_mod_var(int n) {
    int i, s = 0;
    for (i = 0; i < n; i++) { s += i; if (i == 2) i += 2; }
    return s;
}
int f_mod_bound(int n) {
    int i, s = 0;
    for (i = 0; i < n; i++) { s += i; n--; }
    return s;
}
int f_side_bound() {
    int i, s = 0;
    g_lim = 6;
    for (i = 0; i < get_lim(); i++) { s += i; }
    return s;
}
int f_cont(int n) {
    int i, s = 0;
    for (i = 0; i < n; i++) { if (i == 2) continue; s += i; }
    return s * 100 + i;
}
int f_outer_read(int n) {
    int k = 0, i = 9, s = 0;
    while (k < 2) {
        s += i;
        for (i = 0; i < n; i++) { s += i; }
        k++;
    }
    return s;
}
int main() {
    printf("%d %d %d %d %d %d %d %d\\n",
        f_range(5), f_live_after(5), f_live_after(0),
        f_mod_var(7), f_mod_bound(10), f_side_bound(),
        f_cont(5), f_outer_read(4));
    return 0;
}
"""
        py = run_vs_gcc(tmp, "forloops", c_for)
        fn_range = py[py.index("def f_range("):py.index("def f_live_after(")]
        fn_live = py[py.index("def f_live_after("):py.index("def f_mod_var(")]
        fn_modv = py[py.index("def f_mod_var("):py.index("def f_mod_bound(")]
        fn_modb = py[py.index("def f_mod_bound("):py.index("def f_side_bound(")]
        fn_cont = py[py.index("def f_cont("):py.index("def f_outer_read(")]
        assert "for i in range(n):" in fn_range, f"expected range() in f_range:\n{fn_range}"
        assert "while i < n:" in fn_live, f"expected while in f_live_after:\n{fn_live}"
        assert "while i < n:" in fn_modv, f"expected while in f_mod_var:\n{fn_modv}"
        assert "while i < n:" in fn_modb, f"expected while in f_mod_bound:\n{fn_modb}"
        assert "_f1 = True" in fn_cont, f"expected _f1 fallback in f_cont:\n{fn_cont}"

        # --trap disables range()
        py_trap = compile_py(c_for, ["--trap"])
        fn_range_t = py_trap[py_trap.index("def f_range("):py_trap.index("def f_live_after(")]
        assert "for i in range" not in fn_range_t, "--trap must not emit range()"

        # 5. --strip omits _LMAP
        py_norm = compile_py("int main(){return 0;}\n")
        py_strip = compile_py("int main(){return 0;}\n", ["--strip"])
        assert "_LMAP = [" in py_norm
        assert "_LMAP = [" not in py_strip
        # Verify stripped output runs cleanly
        sp = os.path.join(tmp, "stripped.py")
        with open(sp, "w") as f:
            f.write(py_strip)
        subprocess.run([sys.executable, sp], check=True)

    print("v85_codegen: all checks passed")


if __name__ == "__main__":
    main()
