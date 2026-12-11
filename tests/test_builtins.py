#!/usr/bin/env python3
"""Tests for v8.16: runtime isolation from user globals/functions shadowing Python builtins & modules."""
import ast
import builtins
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.getcwd()
STAGE1 = os.path.join(ROOT, "otcc_py.py")
SRC_C = os.path.join(ROOT, "otcc_py.c")

C_RESERVED = {
    "int", "char", "short", "long", "float", "double", "void", "signed", "unsigned", "sizeof",
    "if", "else", "while", "for", "return", "break", "continue",
    "extern", "static", "const", "inline", "_BitInt",
    "main", "printf", "fprintf", "putchar", "getchar", "atoi",
    "malloc", "calloc", "free", "memcpy", "memmove", "memset", "exit",
    "stdout", "stderr", "EOF",
}


def valid_c_builtin_names():
    names = sorted(set(dir(builtins)) | {"sys", "os", "bisect"})
    out = []
    for n in names:
        if n in C_RESERVED:
            continue
        if re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", n):
            out.append(n)
    return out


def run_modes(c_src, td, name, stdin_bytes=b"", modes=None, stage0_san=None, expect_lsan=False):
    if expect_lsan and modes is None:
        modes = [("--asan", ["--asan"]), ("--asan --no-inline", ["--asan", "--no-inline"])]
    modes = modes or [
        ("default", []),
        ("no-inline", ["--no-inline"]),
        ("trap", ["--trap"]),
        ("compact", ["--compact"]),
    ]
    outs = {}
    for label, flags in modes:
        cp = subprocess.run(
            [sys.executable, STAGE1, "--src", name] + flags,
            input=c_src.encode("utf-8"),
            capture_output=True,
        )
        assert cp.returncode == 0, f"{name} ({label}): compile failed:\n{cp.stderr.decode()}"
        assert cp.stderr == b"", f"{name} ({label}): unexpected compiler stderr:\n{cp.stderr.decode()}"
        if stage0_san is not None and label in ("default", "no-inline"):
            cs = subprocess.run(
                [stage0_san, "--src", name] + flags,
                input=c_src.encode("utf-8"),
                capture_output=True,
            )
            assert cs.returncode == 0, f"{name} ({label}): stage0_san failed:\n{cs.stderr.decode()}"
            assert cs.stdout == cp.stdout, f"{name} ({label}): stage0_san != otcc_py.py"
        py_path = os.path.join(td, f"{name}.{label}.py")
        with open(py_path, "wb") as f:
            f.write(cp.stdout)
        r = subprocess.run([sys.executable, py_path], input=stdin_bytes, capture_output=True)
        if expect_lsan and label != "compact":
            assert r.returncode == 1, f"{name} ({label}): expected LSan exit 1, got {r.returncode}:\n{r.stderr.decode()}"
            assert "[ASan/LSan] leaked" in r.stderr.decode(), (
                f"{name} ({label}): expected LSan report, got:\n{r.stderr.decode()}"
            )
        else:
            assert r.returncode == 0, f"{name} ({label}): runtime failed:\n{r.stderr.decode()}"
            assert r.stderr == b"", f"{name} ({label}): unexpected runtime stderr:\n{r.stderr.decode()}"
        outs[label] = r.stdout.decode("utf-8")
    first = outs[modes[0][0]]
    for label, _ in modes[1:]:
        assert outs[label] == first, f"{name}: {label} stdout {outs[label]!r} != {first!r}"
    return first


def main():
    names = valid_c_builtin_names()
    assert len(names) >= 100, f"expected >=100 builtin names, got {len(names)}"

    with tempfile.TemporaryDirectory() as td:
        stage0_san = os.path.join(td, "stage0_san")
        r_san = subprocess.run(
            ["gcc", "-O1", "-g", "-fsanitize=address,undefined",
             "-fno-sanitize-recover=all", SRC_C, "-o", stage0_san],
            input="", capture_output=True, text=True,
        )
        if r_san.returncode != 0:
            stage0_san = None

        # 1. Exact `sum` + 8-byte leak example from v7 bug report
        c_sum_leak = r"""
int sum(int *a, int n) {
    int s = 0;
    int i;
    for (i = 0; i < n; i++) s = s + a[i];
    return s;
}
int main() {
    int *p;
    p = (int *)malloc(8);
    p[0] = 1;
    p[1] = 2;
    printf("%d\n", sum(p, 2));
    return 0;
}
"""
        out_sum = run_modes(c_sum_leak, td, "t_sum_leak.c", stage0_san=stage0_san, expect_lsan=True)
        assert out_sum == "3\n", out_sum
        print("   sum() + 8-byte leak: output == 3 and LSan report clean ok")

        # 2. All dir(builtins) + sys/os/bisect as global `int X = 3;`
        #    exercising printf/%s/%x, malloc/free, getchar, __fopen_r/__fgetc/__fclose, and LSan
        data_file = os.path.join(td, "hello.txt")
        with open(data_file, "wb") as f:
            f.write(b"AB")
        data_file_c = data_file.replace("\\", "\\\\")

        glb_decls = "\n".join(f"int {n} = 3;" for n in names)
        glb_sum_expr = " + ".join(names[:20])
        c_all_glbs = f"""
{glb_decls}
int main() {{
    int *p = (int *)malloc(16);
    p[0] = {glb_sum_expr};
    int c = getchar();
    int *fp = __fopen_r("{data_file_c}");
    int f0 = __fgetc(fp);
    int f1 = __fgetc(fp);
    __fclose(fp);
    printf("%s %d %x %c%c %d\\n", "ok", p[0], p[0], f0, f1, c);
    free(p);
    return 0;
}}
"""
        out_g = run_modes(c_all_glbs, td, "t_all_glbs.c", stdin_bytes=b"Z", stage0_san=stage0_san)
        assert out_g == "ok 60 3c AB 90\n", out_g
        print(f"   all {len(names)} dir(builtins)+modules as global int (default/--no-inline/--trap/--compact) ok")

        # 3. All dir(builtins) + sys/os/bisect as user functions `int X(int a) { return a + 1; }`
        fn_decls = "\n".join(f"int {n}(int a) {{ return a + 1; }}" for n in names)
        fn_calls = " + ".join(f"{n}(2)" for n in ["len", "sum", "str", "chr", "format", "open", "reversed", "id", "sys", "os", "bisect", "isinstance", "memoryview", "bytearray"])
        c_all_fns = f"""
{fn_decls}
int main() {{
    int *p = (int *)malloc(16);
    p[0] = {fn_calls};
    int c = getchar();
    int *fp = __fopen_r("{data_file_c}");
    int f0 = __fgetc(fp);
    __fclose(fp);
    printf("%s %d %x %c %d\\n", "fn", p[0], p[0], f0, c);
    free(p);
    return 0;
}}
"""
        out_f = run_modes(c_all_fns, td, "t_all_fns.c", stdin_bytes=b"Q", stage0_san=stage0_san)
        assert out_f == "fn 42 2a A 81\n", out_f
        print(f"   all {len(names)} dir(builtins)+modules as user functions (default/--no-inline/--trap/--compact) ok")

        # 4. Intentional leak with all builtin functions defined (tests LSan sum/len/str/list/reversed)
        c_fn_leak = f"""
{fn_decls}
int main() {{
    int *p = (int *)malloc(12);
    p[0] = len(5) + sum(6);
    printf("%d\\n", p[0]);
    return 0;
}}
"""
        out_fl = run_modes(c_fn_leak, td, "t_fn_leak.c", stage0_san=stage0_san, expect_lsan=True)
        assert out_fl == "13\n", out_fl
        print("   LSan with all builtin functions shadowed ok")

        # 5. AST audit regression lock: zero bare builtins/modules in runtime & epilog
        forbidden = set(dir(builtins)) | {"sys", "os", "bisect"}
        allowed = {"True", "False", "None", "range", "globals", "__name__"}
        sample_c = b'int main() { printf("%d\\n", 1); return 0; }\n'
        for lbl, flags, skip in [
            ("default", [], 9),
            ("--asan", ["--asan"], 9),
            ("--no-asan", ["--no-asan"], 9),
            ("--compact", ["--compact"], 4),
            ("--emit-rt", ["--emit-rt"], 9),
        ]:
            cp = subprocess.run([sys.executable, STAGE1] + flags, input=sample_c, capture_output=True, check=True)
            tree = ast.parse(cp.stdout.decode())
            bad = [
                (n.lineno, n.id)
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)
                and n.lineno > skip and n.id in forbidden and n.id not in allowed
            ]
            assert not bad, f"AST audit {lbl}: bare builtins/modules found: {bad[:10]}"
        print("   AST audit (default/--no-asan/--compact/--emit-rt): 0 bare builtins/modules ok")

    print("ALL BUILTIN ISOLATION TESTS PASSED!")


if __name__ == "__main__":
    main()
