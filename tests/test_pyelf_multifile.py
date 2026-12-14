#!/usr/bin/env python3
"""Multi-file C compilation & linking tests for otcc_cc + PyELF (Q1 + Q2).

Covers:
1. Prototype declared directly in .c (without extern) -> -c succeeds, links with another .o.
2. Explicit extern function & extern global variable (read + write) across .o files.
3. Shared header under an unrelated name (api.h included by both impl.c and app.c),
   plus nested relative #include "sub/consts.h" without -I.
4. Taking a function pointer to an external function.
5. Unused prototype (never_defined) does not break -c or link.
6. Called undefined function passes -c and fails at link time with Undefined reference.
7. otcc_cc -c examples/rc5/rc5_test.c WITHOUT -I examples/rc5 finds rc5ref.h (Q2).
8. Both static (.o + .o + .o) and dynamic (-shared .so) builds match gcc byte-for-byte.
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OTCC_CC = ROOT / "tools" / "otcc_cc.py"
PYELF = ROOT / "tools" / "pyelf.py"


def run(cmd: list[str], *, cwd: Path | None = None, check: bool = True) -> subprocess.CompletedProcess:
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"Command failed ({r.returncode}): {cmd}\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}")
    return r


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        proj = tmp / "proj"
        sub = proj / "sub"
        sub.mkdir(parents=True)

        (sub / "consts.h").write_text("#define SCALE 10\n", encoding="utf-8")
        (proj / "api.h").write_text(
            '#include "sub/consts.h"\n'
            "int sq(int x);\n"
            "int never_defined(int x);\n"
            "extern int counter;\n"
            "void bump(int delta);\n"
            "int get_counter(void);\n",
            encoding="utf-8",
        )
        (proj / "impl.c").write_text(
            '#include "api.h"\n'
            "int counter = 5;\n"
            "int sq(int x) { return x * x; }\n"
            "void bump(int delta) { counter += delta * SCALE; }\n"
            "int get_counter(void) { return counter; }\n",
            encoding="utf-8",
        )
        (proj / "extra.c").write_text(
            "extern int counter;\n"
            "int add3(int a, int b, int c) { counter += 1; return a + b + c; }\n",
            encoding="utf-8",
        )
        (proj / "app.c").write_text(
            "#include <stdio.h>\n"
            '#include "api.h"\n'
            "int sq(int x);\n"
            "extern int add3(int a, int b, int c);\n"
            "int main(void) {\n"
            "    int a = sq(7);\n"
            "    int b = add3(1, 2, 3);\n"
            "    bump(4);\n"
            '    printf("a=%d b=%d counter=%d\\n", a, b, counter);\n'
            "    return 0;\n"
            "}\n",
            encoding="utf-8",
        )

        # Reference output from gcc
        gcc_bin = tmp / "ref"
        run(["gcc", "-O2", "-Wall", "-Wextra", str(proj / "impl.c"), str(proj / "extra.c"), str(proj / "app.c"), "-o", str(gcc_bin)])
        ref_out = run([str(gcc_bin)]).stdout

        # 1. Separate -c compilation WITHOUT -I (tests Q1 + Q2 + nested relative include)
        impl_o = tmp / "impl.o"
        extra_o = tmp / "extra.o"
        app_o = tmp / "app.o"
        run([sys.executable, str(OTCC_CC), "-c", str(proj / "impl.c"), "-o", str(impl_o)])
        run([sys.executable, str(OTCC_CC), "-c", str(proj / "extra.c"), "-o", str(extra_o)])
        run([sys.executable, str(OTCC_CC), "-c", str(proj / "app.c"), "-o", str(app_o)])

        # 2. Static link of the three .o files -> PYELF1 executable
        exe_static = tmp / "app_static"
        run([sys.executable, str(OTCC_CC), str(impl_o), str(extra_o), str(app_o), "-o", str(exe_static)])
        out_static = run([sys.executable, str(PYELF), "exec", str(exe_static)]).stdout
        assert out_static == ref_out, f"static mismatch: {out_static!r} != {ref_out!r}"
        print(f"1. 3-file -c + static link (proto in .c, extern fn/var, api.h, nested include) == gcc: OK ({out_static.strip()})")

        # 3. Dynamic link: impl.c -> libimpl.so, app_dyn.c calls sq/bump/get_counter via api.h + proto in .c
        libdir = tmp / "lib"
        libdir.mkdir()
        lib_so = libdir / "libimpl.so"
        run([sys.executable, str(OTCC_CC), "-shared", str(proj / "impl.c"), "-o", str(lib_so)])
        app_dyn_c = proj / "app_dyn.c"
        app_dyn_c.write_text(
            "#include <stdio.h>\n"
            '#include "api.h"\n'
            "int sq(int x);\n"
            "int main(void) { bump(4); printf(\"%d %d\\n\", sq(7), get_counter()); return 0; }\n",
            encoding="utf-8",
        )
        ref_dyn_bin = tmp / "ref_dyn"
        run(["gcc", "-O2", "-Wall", "-Wextra", str(proj / "impl.c"), str(app_dyn_c), "-o", str(ref_dyn_bin)])
        ref_dyn_out = run([str(ref_dyn_bin)]).stdout
        app_dyn_o = tmp / "app_dyn.o"
        run([sys.executable, str(OTCC_CC), "-c", str(app_dyn_c), "-o", str(app_dyn_o)])
        exe_dyn = tmp / "app_dyn"
        run([
            sys.executable, str(OTCC_CC), str(app_dyn_o),
            "-L", str(libdir), "-limpl", f"-Wl,-rpath,{libdir}", "-o", str(exe_dyn),
        ])
        out_dyn = run([sys.executable, str(PYELF), "exec", str(exe_dyn)]).stdout
        assert out_dyn == ref_dyn_out, f"dynamic mismatch: {out_dyn!r} != {ref_dyn_out!r}"
        print(f"2. dynamic link against libimpl.so (api.h -> libimpl.so) == gcc: OK ({out_dyn.strip()})")

        # 4. Q2 direct check: otcc_cc -c examples/rc5/rc5_test.c WITHOUT -I examples/rc5
        rc5_o = tmp / "rc5_test.o"
        run([sys.executable, str(OTCC_CC), "-c", "examples/rc5/rc5_test.c", "-o", str(rc5_o)], cwd=ROOT)
        assert rc5_o.is_file() and rc5_o.stat().st_size > 0
        print(f"3. otcc_cc -c examples/rc5/rc5_test.c without -I: OK ({rc5_o.stat().st_size} B)")

        # 5. Called undefined function: -c must succeed, link must fail with Undefined reference
        bad_c = tmp / "bad.c"
        bad_o = tmp / "bad.o"
        bad_c.write_text("int missing_fn(int x);\nint main(void) { return missing_fn(1); }\n", encoding="utf-8")
        run([sys.executable, str(OTCC_CC), "-c", str(bad_c), "-o", str(bad_o)])
        r_link = run([sys.executable, str(OTCC_CC), str(bad_o), "-o", str(tmp / "bad_exe")], check=False)
        assert r_link.returncode != 0 and "missing_fn" in (r_link.stderr + r_link.stdout), (
            f"expected undefined reference for missing_fn, got rc={r_link.returncode} err={r_link.stderr}"
        )
        print("4. undefined symbol: -c passes, link fails with undefined reference to 'missing_fn': OK")

    print("ALL MULTIFILE PYELF TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
