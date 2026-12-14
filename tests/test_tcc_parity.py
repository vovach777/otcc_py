#!/usr/bin/env python3
"""Side-by-side CLI and runtime parity test: native `tcc` vs `tools/otcc_cc.py`.

Runs identical TCC commands through both native `tcc` (when available via $TCC,
/tmp/tcc_native/tcc, or PATH) and `tools/otcc_cc.py`, asserting identical exit
codes, stdout, output file placement, direct ./prog execution, -shared multi-file
libraries, -soname, -rpath / LD_LIBRARY_PATH, -run argv propagation, stdin `-`,
-lm, -D/-U, and clean link errors.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OTCC_CC = [sys.executable, str(ROOT / "tools" / "otcc_cc.py")]


def _find_native_tcc() -> list[str] | None:
    cand = os.environ.get("TCC")
    if cand and Path(cand).is_file():
        tcc_bin = Path(cand)
    elif Path("/tmp/tcc_native/tcc").is_file():
        tcc_bin = Path("/tmp/tcc_native/tcc")
    else:
        found = shutil.which("tcc")
        if not found:
            return None
        tcc_bin = Path(found)

    cmd = [str(tcc_bin)]
    tcc_dir = tcc_bin.parent
    if (tcc_dir / "libtcc1.a").is_file():
        cmd.append(f"-B{tcc_dir}")
    # Locate tinycc/include if running from a local sandbox build
    tinycc_inc = ROOT.parent / "tinycc" / "include"
    if (tinycc_inc / "stddef.h").is_file():
        cmd.append(f"-I{tinycc_inc}")
    return cmd


def _run(
    cmd: list[str],
    *,
    cwd: Path,
    stdin_text: str | None = None,
    env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        input=stdin_text,
        capture_output=True,
        text=True,
        env=env,
    )


def _write_fixture(base: Path) -> None:
    sub = base / "sub"
    sub.mkdir()
    (sub / "defs.h").write_text("#define SCALE 10\n", encoding="utf-8")
    (sub / "a.c").write_text(
        '#include "defs.h"\n'
        "int add_scaled(int x, int y) { return (x + y) * SCALE; }\n",
        encoding="utf-8",
    )
    (sub / "b.c").write_text(
        "int add_scaled(int x, int y);\n"
        "int compute(int v) { return add_scaled(v, 3) + 1; }\n",
        encoding="utf-8",
    )
    (sub / "m.c").write_text(
        "#include <stdio.h>\n"
        "int compute(int v);\n"
        "int main(int argc, char **argv) {\n"
        '    printf("%d|%d|%s\\n", compute(4), argc, argc > 1 ? argv[1] : "none");\n'
        "    return 7;\n"
        "}\n",
        encoding="utf-8",
    )
    (sub / "undef.c").write_text(
        "int missing_fn(int x);\n"
        "int main(void) { return missing_fn(1); }\n",
        encoding="utf-8",
    )
    (sub / "dup1.c").write_text("int dup_sym(void) { return 1; }\n", encoding="utf-8")
    (sub / "dup2.c").write_text("int dup_sym(void) { return 2; }\nint main(void) { return dup_sym(); }\n", encoding="utf-8")
    (sub / "macros.c").write_text(
        "#include <stdio.h>\n"
        "int main(void) {\n"
        "#ifdef DROPME\n"
        '    printf("bad\\n");\n'
        "#else\n"
        '    printf("%d\\n", VAL);\n'
        "#endif\n"
        "    return 0;\n"
        "}\n",
        encoding="utf-8",
    )


def _run_suite(cc_cmd: list[str], label: str) -> dict[str, tuple[int, str]]:
    res: dict[str, tuple[int, str]] = {}
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        _write_fixture(d)

        # 1. -v / --version
        ver_cmd = (cc_cmd[:2] if cc_cmd[0] == sys.executable else cc_cmd[:1]) + ["-v"]
        r = _run(ver_cmd, cwd=d)
        assert r.returncode == 0, f"{label} -v failed: {r.stderr}"
        assert (r.stdout + r.stderr).strip(), f"{label} -v empty output"
        res["version_rc"] = (r.returncode, "ok")

        # 2. -c sub/a.c (without -o) -> must emit ./a.o in cwd, NOT sub/a.o
        r = _run(cc_cmd + ["-c", "sub/a.c"], cwd=d)
        assert r.returncode == 0, f"{label} -c sub/a.c failed: {r.stderr}"
        assert (d / "a.o").is_file(), f"{label} did not create ./a.o in cwd"
        assert not (d / "sub" / "a.o").exists(), f"{label} wrongly created sub/a.o"
        res["c_cwd"] = (0, "a.o")

        # 3. Separate compile + link + direct ./prog execution
        assert _run(cc_cmd + ["-c", "sub/b.c"], cwd=d).returncode == 0
        assert _run(cc_cmd + ["-c", "sub/m.c", "-o", "m_custom.o"], cwd=d).returncode == 0
        r = _run(cc_cmd + ["a.o", "b.o", "m_custom.o", "-lm", "-o", "prog"], cwd=d)
        assert r.returncode == 0, f"{label} link failed: {r.stderr}"
        r = _run(["./prog", "hello"], cwd=d)
        res["static_exec"] = (r.returncode, r.stdout)

        # 4. Default output a.out
        r = _run(cc_cmd + ["sub/a.c", "sub/b.c", "sub/m.c"], cwd=d)
        assert r.returncode == 0, f"{label} default a.out link failed: {r.stderr}"
        assert (d / "a.out").is_file(), f"{label} did not create ./a.out"
        r = _run(["./a.out", "def"], cwd=d)
        res["default_aout"] = (r.returncode, r.stdout)

        # 5. Multi-file -shared + -Wl,-rpath + direct ./prog_rpath execution
        libdir = d / "libs"
        libdir.mkdir()
        r = _run(cc_cmd + ["-shared", "sub/a.c", "sub/b.c", "-o", "libs/libab.so"], cwd=d)
        assert r.returncode == 0, f"{label} multi-file -shared failed: {r.stderr}"
        r = _run(cc_cmd + ["sub/m.c", "-Llibs", "-lab", "-Wl,-rpath,libs", "-o", "prog_rpath"], cwd=d)
        assert r.returncode == 0, f"{label} link -shared rpath failed: {r.stderr}"
        r = _run(["./prog_rpath", "dyn"], cwd=d)
        res["shared_rpath"] = (r.returncode, r.stdout)

        # 6. Multi-file -shared with top-level -soname + LD_LIBRARY_PATH
        r = _run(
            cc_cmd + ["-shared", "-soname", "libab.so.1", "sub/a.c", "sub/b.c", "-o", "libs/libab.so.1"],
            cwd=d,
        )
        assert r.returncode == 0, f"{label} -soname failed: {r.stderr}"
        # Create unversioned symlink libab_s.so -> libab.so.1 for -l lookup
        (libdir / "libabs.so").symlink_to("libab.so.1")
        r = _run(cc_cmd + ["sub/m.c", "-Llibs", "-labs", "-o", "prog_ldpath"], cwd=d)
        assert r.returncode == 0, f"{label} link -soname failed: {r.stderr}"
        env = dict(os.environ)
        env["LD_LIBRARY_PATH"] = str(libdir) + (os.pathsep + env["LD_LIBRARY_PATH"] if env.get("LD_LIBRARY_PATH") else "")
        r = _run(["./prog_ldpath", "soname"], cwd=d, env=env)
        res["shared_soname_ldpath"] = (r.returncode, r.stdout)

        # 7. -run with multiple inputs and program args (no --) + exit code propagation
        r = _run(cc_cmd + ["sub/a.c", "sub/b.c", "-run", "sub/m.c", "runarg", "extra"], cwd=d)
        res["run_multifile"] = (r.returncode, r.stdout)

        # 8. -run - (stdin C source with program args)
        stdin_c = (
            "#include <stdio.h>\n"
            "int main(int c, char **v) {\n"
            '    printf("stdin:%d:%s\\n", c, c > 1 ? v[1] : "none");\n'
            "    return 5;\n"
            "}\n"
        )
        r = _run(cc_cmd + ["-run", "-", "piped"], cwd=d, stdin_text=stdin_c)
        res["run_stdin"] = (r.returncode, r.stdout)

        # 9. -c - -o stdin.o + link + run
        r = _run(cc_cmd + ["-c", "-", "-o", "stdin.o"], cwd=d, stdin_text=stdin_c)
        assert r.returncode == 0, f"{label} -c - failed: {r.stderr}"
        r = _run(cc_cmd + ["stdin.o", "-o", "prog_stdin"], cwd=d)
        assert r.returncode == 0, f"{label} link stdin.o failed: {r.stderr}"
        r = _run(["./prog_stdin", "from_obj"], cwd=d)
        res["compile_stdin"] = (r.returncode, r.stdout)

        # 10. -D and -U flags
        r = _run(cc_cmd + ["-DVAL=123", "-DDROPME=1", "-UDROPME", "-run", "sub/macros.c"], cwd=d)
        res["defines_undefs"] = (r.returncode, r.stdout)

        # 11. Undefined reference -> non-zero rc, clean error (no Python traceback)
        r = _run(cc_cmd + ["sub/undef.c", "-o", "bad_undef"], cwd=d)
        assert r.returncode != 0, f"{label} expected link error on undef.c"
        assert "Traceback" not in r.stderr, f"{label} printed Python traceback: {r.stderr}"
        res["undef_err"] = (1, "err")

        # 12. Duplicate symbol -> non-zero rc, clean error (no Python traceback)
        r = _run(cc_cmd + ["sub/dup1.c", "sub/dup2.c", "-o", "bad_dup"], cwd=d)
        assert r.returncode != 0, f"{label} expected link error on dup1.c+dup2.c"
        assert "Traceback" not in r.stderr, f"{label} printed Python traceback: {r.stderr}"
        res["dup_err"] = (1, "err")

    return res


def main() -> int:
    otcc_res = _run_suite(OTCC_CC, "otcc_cc")
    tcc_cmd = _find_native_tcc()

    expected = {
        "version_rc": (0, "ok"),
        "c_cwd": (0, "a.o"),
        "static_exec": (7, "71|2|hello\n"),
        "default_aout": (7, "71|2|def\n"),
        "shared_rpath": (7, "71|2|dyn\n"),
        "shared_soname_ldpath": (7, "71|2|soname\n"),
        "run_multifile": (7, "71|3|runarg\n"),
        "run_stdin": (5, "stdin:2:piped\n"),
        "compile_stdin": (5, "stdin:2:from_obj\n"),
        "defines_undefs": (0, "123\n"),
        "undef_err": (1, "err"),
        "dup_err": (1, "err"),
    }

    for k, exp in expected.items():
        got = otcc_res[k]
        assert got == exp, f"otcc_cc mismatch on {k}: got={got!r}, expected={exp!r}"

    if tcc_cmd is not None:
        tcc_res = _run_suite(tcc_cmd, "native_tcc")
        for k in expected:
            assert otcc_res[k] == tcc_res[k], (
                f"PARITY MISMATCH on {k}: otcc_cc={otcc_res[k]!r} != native_tcc={tcc_res[k]!r}"
            )
        print(f"ALL {len(expected)}/{len(expected)} TCC PARITY TESTS PASSED (side-by-side vs {' '.join(tcc_cmd[:1])})")
    else:
        print(f"ALL {len(expected)}/{len(expected)} OTCC_CC TESTS PASSED (native tcc not found in environment)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
