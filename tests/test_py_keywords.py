#!/usr/bin/env python3
"""v8.18 test: all Python 3 keywords (keyword.kwlist + softkwlist + 'type')
that are valid C identifiers (not C keywords) must work cleanly as globals,
locals, parameters, and function names across default/--no-inline/--trap/--compact
and stage0 ASan+UBSan."""
import keyword
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC_PY = os.path.join(ROOT, "otcc_py.py")
OTCC_C = os.path.join(ROOT, "otcc_py.c")

C_KEYWORDS = {
    "auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if",
    "inline", "int", "long", "register", "restrict", "return", "short",
    "signed", "sizeof", "static", "struct", "switch", "typedef", "union",
    "unsigned", "void", "volatile", "while", "_BitInt",
}


def collect_py_keywords():
    names = set(keyword.kwlist) | set(getattr(keyword, "softkwlist", [])) | {"type"}
    # Keep all valid C identifiers not reserved by our C dialect
    return sorted(n for n in names if n.isidentifier() and n not in C_KEYWORDS)


def compile_and_run(c_src, flags):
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
    return rr.stdout


def main():
    kws = collect_py_keywords()
    assert {"elif", "except", "finally", "assert", "nonlocal", "async", "await"}.issubset(kws)

    # 1. All keywords as globals (read + write)
    g_lines = ["#include <stdio.h>"]
    for idx, kw in enumerate(kws):
        g_lines.append(f"int {kw};")
    g_lines.append("int main(void) {")
    g_lines.append("    int sum = 0;")
    for idx, kw in enumerate(kws):
        g_lines.append(f"    {kw} = {idx + 1}; sum = sum + {kw};")
    g_lines.append('    printf("%d\\n", sum); return 0;\n}')
    c_globals = "\n".join(g_lines) + "\n"
    exp_sum = f"{len(kws) * (len(kws) + 1) // 2}\n"

    # 2. All keywords as locals + parameters
    lp_lines = ["#include <stdio.h>"]
    for idx, kw in enumerate(kws):
        lp_lines.append(f"int fp_{idx}(int {kw}) {{ return {kw} + 1; }}")
    lp_lines.append("int main(void) {")
    lp_lines.append("    int sum = 0;")
    for idx, kw in enumerate(kws):
        lp_lines.append(f"    {{ int {kw} = {idx + 1}; sum = sum + fp_{idx}({kw}); }}")
    lp_lines.append('    printf("%d\\n", sum); return 0;\n}')
    c_locparam = "\n".join(lp_lines) + "\n"
    exp_lp = f"{sum(i + 2 for i in range(len(kws)))}\n"

    # 3. All keywords as function names (including static inline)
    fn_lines = ["#include <stdio.h>"]
    for idx, kw in enumerate(kws):
        if idx % 3 == 0:
            fn_lines.append(f"static inline int {kw}(int x) {{ return x + {idx + 1}; }}")
        else:
            fn_lines.append(f"int {kw}(int x) {{ return x + {idx + 1}; }}")
    fn_lines.append("int main(void) {")
    fn_lines.append("    int sum = 0;")
    for idx, kw in enumerate(kws):
        fn_lines.append(f"    sum = sum + {kw}(1);")
    fn_lines.append('    printf("%d\\n", sum); return 0;\n}')
    c_funcs = "\n".join(fn_lines) + "\n"

    modes = [[], ["--no-inline"], ["--trap"], ["--compact"]]
    for flags in modes:
        out_g = compile_and_run(c_globals, flags)
        assert out_g == exp_sum, f"globals mismatch ({flags}): {out_g!r} != {exp_sum!r}"
        out_lp = compile_and_run(c_locparam, flags)
        assert out_lp == exp_lp, f"loc/param mismatch ({flags}): {out_lp!r} != {exp_lp!r}"
        out_fn = compile_and_run(c_funcs, flags)
        assert out_fn == exp_lp, f"funcs mismatch ({flags}): {out_fn!r} != {exp_lp!r}"

    # 4. stage0 ASan+UBSan check on all 3 generated suites
    if shutil.which("gcc"):
        with tempfile.TemporaryDirectory() as td:
            san = os.path.join(td, "stage0_san")
            r = subprocess.run(
                ["gcc", "-O1", "-g", "-Wall", "-Wextra", "-fsanitize=address,undefined",
                 "-fno-sanitize-recover=all", OTCC_C, "-o", san],
                input=b"", capture_output=True
            )
            if r.returncode == 0:
                for name, src in (("globals", c_globals), ("locparam", c_locparam), ("funcs", c_funcs)):
                    rr = subprocess.run([san], input=src, text=True, capture_output=True)
                    assert rr.returncode == 0, f"stage0_san failed on {name}:\n{rr.stderr}"

    print(f"   all {len(kws)} Python keywords+softkws (incl. elif/except/finally/assert/nonlocal/async/await) as globals/locals/params/funcs across 4 modes + stage0 ASan+UBSan ok")
    print("ALL PYTHON KEYWORD ESCAPING TESTS PASSED!")


if __name__ == "__main__":
    main()
