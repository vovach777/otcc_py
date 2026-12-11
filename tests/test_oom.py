#!/usr/bin/env python3
"""Tests for v9.3 OOM protection: MemAvailable guard, --mem-reserve, --heap, elastic fallback, and stack guard."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OTCC = str(ROOT / "otcc_py.py")


def compile_c(src: str, flags: list[str], name: str, td: str) -> str:
    c_path = os.path.join(td, name)
    py_path = c_path + ".py"
    with open(c_path, "w", encoding="utf-8") as f:
        f.write(src)
    r = subprocess.run(
        [sys.executable, OTCC, *flags, "--src", name, c_path],
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, f"compile failed ({flags}): {r.stderr}"
    with open(py_path, "w", encoding="utf-8") as f:
        f.write(r.stdout)
    return py_path


def run_py(py_path: str, env_extra: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    return subprocess.run([sys.executable, py_path], capture_output=True, text=True, env=env)


def write_meminfo(td: str, name: str, content: str) -> str:
    p = os.path.join(td, name)
    with open(p, "w", encoding="utf-8") as f:
        f.write(content)
    return p


def main() -> None:
    with tempfile.TemporaryDirectory() as td:
        c_alloc_loop = """
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    int count = 0;
    int i;
    char *p;
    for (i = 0; i < 64; i++) {
        p = malloc(1048576);
        if (!p) break;
        p[0] = (char)(i & 127);
        count++;
    }
    printf("got=%d\\n", count);
    return 0;
}
"""
        # 1. Default mode with small mocked MemAvailable -> malloc returns NULL cleanly
        mi_48 = write_meminfo(td, "mem_48.txt", "MemTotal:       102400 kB\nMemAvailable:    49152 kB\n")
        for label, extra_flags in [("default", ["--stack=1", "--mem-reserve=32"]), ("compact", ["--compact", "--stack=1", "--mem-reserve=32"])]:
            py = compile_c(c_alloc_loop, extra_flags, f"oom_{label}.c", td)
            r = run_py(py, {"OTCC_MEMINFO": mi_48})
            assert r.returncode == 0, f"{label}: rc={r.returncode}, stderr={r.stderr}"
            m = re.match(r"^got=(\d+)$", r.stdout.strip())
            assert m, f"{label}: unexpected stdout {r.stdout!r}"
            got = int(m.group(1))
            assert 8 <= got <= 16, f"{label}: expected 8..16 MiB before NULL, got {got}"
        print("   1. default + --compact malloc(1 MiB) loop stops cleanly at NULL ok")

        # 2. --asan mode with small mocked MemAvailable -> out of memory at file.c:line, exit 1
        mi_40 = write_meminfo(td, "mem_40.txt", "MemTotal:       102400 kB\nMemAvailable:    40960 kB\n")
        py_asan = compile_c(c_alloc_loop, ["--asan", "--mem-reserve=32"], "oom_asan.c", td)
        r = run_py(py_asan, {"OTCC_MEMINFO": mi_40})
        assert r.returncode == 1, f"asan OOM expected rc=1, got {r.returncode}"
        assert re.search(
            r"out of memory: \d+ MiB available, request 1048576 at oom_asan\.c:9",
            r.stderr,
        ), f"asan OOM stderr mismatch: {r.stderr!r}"
        print("   2. --asan OOM diagnostic (out of memory: <avail> MiB available, request <n> at file.c:line) ok")

        # 3. Missing /proc/meminfo or no MemAvailable -> elastic mode (no limit)
        mi_no_avail = write_meminfo(td, "mem_no_avail.txt", "MemTotal:       102400 kB\nMemFree:         10240 kB\n")
        c_alloc_20 = """
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    int i, ok = 0;
    for (i = 0; i < 20; i++) {
        char *p = malloc(1048576);
        if (!p) break;
        p[0] = 1;
        ok++;
    }
    printf("ok=%d\\n", ok);
    return 0;
}
"""
        py_el = compile_c(c_alloc_20, [], "elastic.c", td)
        for env_val in [os.path.join(td, "does_not_exist"), mi_no_avail, ""]:
            r = run_py(py_el, {"OTCC_MEMINFO": env_val})
            assert r.returncode == 0 and r.stdout.strip() == "ok=20", f"elastic failed ({env_val}): {r.stdout!r} {r.stderr!r}"
        print("   3. missing /proc/meminfo & missing MemAvailable -> elastic mode ok")

        # 4. Explicit --heap works always (even when /proc/meminfo is absent) in default & --asan
        py_h4 = compile_c(c_alloc_loop, ["--heap=4", "--stack=1"], "heap4.c", td)
        r = run_py(py_h4, {"OTCC_MEMINFO": os.path.join(td, "does_not_exist")})
        assert r.returncode == 0
        got_h4 = int(r.stdout.strip().split("=")[1])
        assert 1 <= got_h4 <= 4, f"--heap=4 default got {got_h4}"

        py_h4_asan = compile_c(c_alloc_loop, ["--asan", "--heap=4"], "heap4_asan.c", td)
        r = run_py(py_h4_asan, {"OTCC_MEMINFO": os.path.join(td, "does_not_exist")})
        assert r.returncode == 1 and "out of memory:" in r.stderr and "heap4_asan.c:9" in r.stderr, f"--heap=4 asan: {r.stderr!r}"
        print("   4. explicit --heap=4 enforced without /proc/meminfo in default and --asan ok")

        # 5. Stack region respects MemAvailable guard -> 'stack overflow'
        c_big_stk = """
#include <stdio.h>
int f(void) {
    char buf[4194304];
    buf[0] = 1;
    buf[4194303] = 2;
    return buf[0] + buf[4194303];
}
int main(void) {
    printf("%d\\n", f());
    return 0;
}
"""
        mi_34 = write_meminfo(td, "mem_34.txt", "MemTotal:       102400 kB\nMemAvailable:    34816 kB\n")
        for label, flags in [("default", ["--stack=8", "--mem-reserve=32"]), ("asan", ["--asan", "--stack=8", "--mem-reserve=32"])]:
            py_stk = compile_c(c_big_stk, flags, f"stk_oom_{label}.c", td)
            r = run_py(py_stk, {"OTCC_MEMINFO": mi_34})
            assert r.returncode == 1 and "stack overflow" in r.stderr, f"stack guard ({label}): rc={r.returncode} stderr={r.stderr!r}"
        print("   5. stack growth checked against MemAvailable -> 'stack overflow' in default and --asan ok")

        # 6. CLI validation for --mem-reserve=
        for bad in ["--mem-reserve=abc", "--mem-reserve=-1", "--mem-reserve="]:
            r = subprocess.run([sys.executable, OTCC, bad], input="int main(){return 0;}\n", capture_output=True, text=True)
            assert r.returncode != 0, f"expected error for {bad}"
        r = subprocess.run([sys.executable, OTCC, "--mem-reserve=0"], input="int main(){return 0;}\n", capture_output=True, text=True)
        assert r.returncode == 0, f"--mem-reserve=0 failed: {r.stderr}"
        print("   6. CLI validation for --mem-reserve= ok")

    print("ALL OOM TESTS PASSED")


if __name__ == "__main__":
    main()
