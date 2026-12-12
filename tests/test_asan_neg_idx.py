"""Tests for ASan negative-index detection on bare pointers/arrays, --no-asan, and --indent=N."""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")


def build_and_run(td, name, src, flags=None):
    r = subprocess.run([sys.executable, OTCC] + (flags or []) + ["--src", name + ".c"],
                       input=src.encode(), capture_output=True, check=True)
    p = os.path.join(td, name + ".py")
    with open(p, "wb") as f:
        f.write(r.stdout)
    res = subprocess.run([sys.executable, p], input=b"", capture_output=True)
    return r.stdout.decode(), res


def main():
    with tempfile.TemporaryDirectory() as td:
        # 1. Negative read/write on malloc, local array, global array, _aset, _ainc
        cases = [
            ("malloc_rd", """
#include <stdio.h>
#include <stdlib.h>
int main() {
    unsigned char *p = malloc(8);
    int i = 0;
    while (i < 8) { p[i] = i; i++; }
    i = -1;
    printf("%d\\n", p[i]);
    free(p);
    return 0;
}
"""),
            ("malloc_wr", """
#include <stdlib.h>
int main() {
    unsigned char *p = malloc(8);
    int i = -1;
    p[i] = 42;
    free(p);
    return 0;
}
"""),
            ("local_rd", """
#include <stdio.h>
int main() {
    int a[8];
    int i = 0;
    while (i < 8) { a[i] = i; i++; }
    i = -1;
    printf("%d\\n", a[i]);
    return 0;
}
"""),
            ("local_wr", """
int main() {
    int a[8];
    int i = -1;
    a[i] = 99;
    return 0;
}
"""),
            ("global_rd", """
#include <stdio.h>
int g[8];
int main() {
    int i = 0;
    while (i < 8) { g[i] = i; i++; }
    i = -1;
    printf("%d\\n", g[i]);
    return 0;
}
"""),
            ("global_wr", """
int g[8];
int main() {
    int i = -1;
    g[i] = 5;
    return 0;
}
"""),
            ("aset_neg", """
int g[8];
int main() {
    int i = -1, x;
    x = (g[i] = 5);
    return x;
}
"""),
            ("ainc_neg", """
int g[8];
int main() {
    int i = -1;
    return g[i]++;
}
"""),
        ]
        for name, src in cases:
            _, res = build_and_run(td, name, src, ["--asan"])
            assert res.returncode == 1 and b"[ASan] negative out-of-bounds" in res.stderr, (name, res.returncode, res.stderr)

        # 2. Valid interior pointer p = buf + 4; p[-1] MUST still succeed
        valid_interior = """
#include <stdio.h>
#include <stdlib.h>
int main() {
    int *buf = malloc(8 * 4);
    int i = 0;
    while (i < 8) { buf[i] = i * 10; i++; }
    int *p = buf + 4;
    p[-1] = 777;
    printf("%d %d\\n", p[-1], buf[3]);
    free(buf);
    return 0;
}
"""
        _, res = build_and_run(td, "valid_int", valid_interior)
        assert res.returncode == 0 and res.stdout == b"777 777\n", (res.returncode, res.stdout, res.stderr)

        # 3. --no-asan: omits _LIVE, _rd, _wr, _stk, _check_leaks, line args; valid program runs cleanly
        no_asan_prog = """
#include <stdio.h>
#include <stdlib.h>
int f(int x) {
    int a[4];
    int *q = &x;
    a[0] = *q + 1;
    return a[0];
}
int main() {
    int *p = malloc(16);
    p[0] = f(41);
    printf("%d\\n", p[0]);
    return 0; /* intentional leak: silent under --no-asan */
}
"""
        code, res = build_and_run(td, "noasan", no_asan_prog, ["--no-asan"])
        assert res.returncode == 0 and res.stdout == b"42\n" and res.stderr == b"", (res.returncode, res.stdout, res.stderr)
        assert "_LIVE" not in code and "_rd(" not in code and "_neg(" not in code and "_stk" not in code and "_check_leaks" not in code

        # 4. Modular --emit-rt --no-asan + mismatch check
        md = os.path.join(td, "mod_na")
        os.makedirs(md)
        rt = subprocess.run([sys.executable, OTCC, "--emit-rt", "--no-asan"], capture_output=True, check=True).stdout
        with open(os.path.join(md, "otcc_rt.py"), "wb") as f:
            f.write(rt)
        m_ok = subprocess.run([sys.executable, OTCC, "--use-rt", "--no-asan"], input=no_asan_prog.encode(), capture_output=True, check=True).stdout
        with open(os.path.join(md, "main_ok.py"), "wb") as f:
            f.write(m_ok)
        res = subprocess.run([sys.executable, os.path.join(md, "main_ok.py")], cwd=md, input=b"", capture_output=True)
        assert res.returncode == 0 and res.stdout == b"42\n" and res.stderr == b"", (res.returncode, res.stdout, res.stderr)
        m_bad = subprocess.run([sys.executable, OTCC, "--use-rt", "--asan"], input=no_asan_prog.encode(), capture_output=True, check=True).stdout
        with open(os.path.join(md, "main_bad.py"), "wb") as f:
            f.write(m_bad)
        res_bad = subprocess.run([sys.executable, os.path.join(md, "main_bad.py")], cwd=md, input=b"", capture_output=True)
        assert res_bad.returncode != 0 and b"ASan mode mismatch" in res_bad.stderr, (res_bad.returncode, res_bad.stderr)

        # 5. --indent=1, --indent=2, and invalid --indent=0
        c_ind = "int main() { int x = 1; if (x) { return 0; } return 1; }\n"
        code1, res1 = build_and_run(td, "ind1", c_ind, ["--indent=1"])
        assert res1.returncode == 0 and "\n x = 1\n" in code1 and "\n  return 0\n" in code1
        code2, res2 = build_and_run(td, "ind2", c_ind, ["--indent=2"])
        assert res2.returncode == 0 and "\n  x = 1\n" in code2 and "\n    return 0\n" in code2
        bad_ind = subprocess.run([sys.executable, OTCC, "--indent=0"], input=c_ind.encode(), capture_output=True)
        assert bad_ind.returncode == 2

    print("asan_neg_idx + --no-asan + --indent: all checks passed")


if __name__ == "__main__":
    main()
