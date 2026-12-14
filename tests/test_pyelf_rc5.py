#!/usr/bin/env python3
"""End-to-end PyELF test on otcc_py + RC5REF.C module."""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OTCC = ROOT / "otcc_py.py"
PYELF = ROOT / "tools" / "pyelf.py"
RC5_DIR = ROOT / "examples" / "rc5"


def run(cmd: list[str], *, stdin_bytes: bytes | None = None, cwd: Path | None = None, env: dict[str, str] | None = None) -> str:
    r = subprocess.run(cmd, input=stdin_bytes, cwd=cwd, env=env, capture_output=True)
    if r.returncode != 0:
        raise AssertionError(
            f"CMD FAILED ({r.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{r.stdout.decode('utf-8', 'replace')}\n"
            f"STDERR:\n{r.stderr.decode('utf-8', 'replace')}"
        )
    return r.stdout.decode("utf-8")


def main() -> None:
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        rc5_c = (RC5_DIR / "rc5ref.c").read_bytes()
        main_c = (RC5_DIR / "rc5_test.c").read_bytes()

        # 1. Compile otcc_rt, rc5ref (--mod), rc5_test (--use-rt)
        rt_py = tmp / "otcc_rt.py"
        mod_py = tmp / "rc5ref.py"
        main_py = tmp / "rc5_test.py"
        rt_py.write_text(run([sys.executable, str(OTCC), "--emit-rt"]), encoding="utf-8")
        mod_py.write_text(
            run([sys.executable, str(OTCC), "--mod", "rc5ref", "-I", str(RC5_DIR)], stdin_bytes=rc5_c),
            encoding="utf-8",
        )
        main_py.write_text(
            run([sys.executable, str(OTCC), "--use-rt", "-I", str(RC5_DIR)], stdin_bytes=main_c),
            encoding="utf-8",
        )

        # Reference modular Python run
        ref_out = run([sys.executable, str(main_py)], cwd=tmp)
        assert "V1 ct=eedba521 6d8f4b15 dt=00000000 00000000 match=1" in ref_out
        assert ref_out.count("match=1") == 6

        # Full byte-for-byte parity with gcc -O2 (both encrypt & decrypt!)
        if shutil.which("gcc"):
            exe = tmp / "rc5_gcc"
            run(["gcc", "-O2", "-Wall", "-Wextra", str(RC5_DIR / "rc5ref.c"), str(RC5_DIR / "rc5_test.c"), "-o", str(exe)])
            gcc_out = run([str(exe)])
            assert gcc_out == ref_out, f"gcc mismatch:\nGCC:\n{gcc_out}\nOTCC:\n{ref_out}"
            print("1. gcc -O2 -Wall -Wextra full byte-for-byte parity (6 vectors, encrypt+decrypt): OK")

        # 2. Pack otcc_rt & rc5ref into PYELF1 (.pyelf and compressed .pyelfz)
        rt_elf = tmp / "otcc_rt.pyelf"
        rt_elfz = tmp / "otcc_rt.pyelfz"
        mod_elf = tmp / "rc5ref.pyelf"
        mod_elfz = tmp / "rc5ref.pyelfz"
        print("2.", run([sys.executable, str(PYELF), "pack-rt", str(rt_py), "-o", str(rt_elf)]).strip())
        print("  ", run([sys.executable, str(PYELF), "pack-rt", str(rt_py), "-z", "-o", str(rt_elfz)]).strip())
        print("  ", run([sys.executable, str(PYELF), "pack-mod", str(mod_py), "--name", "rc5ref", "-o", str(mod_elf)]).strip())
        print("  ", run([sys.executable, str(PYELF), "pack-mod", str(mod_py), "--name", "rc5ref", "-z", "-o", str(mod_elfz)]).strip())

        # 3. Dynamic loader: run main_py in isolated dir WITHOUT otcc_rt.py or rc5ref.py on disk
        iso = tmp / "isolated"
        iso.mkdir()
        iso_main = iso / "rc5_test.py"
        shutil.copy(main_py, iso_main)
        iso_env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
        dyn_out = run(
            [sys.executable, "-I", str(PYELF), "exec", "--rt", str(rt_elfz), "--mod", str(mod_elfz), str(iso_main)],
            cwd=iso,
            env=iso_env,
        )
        assert dyn_out == ref_out, f"dynamic exec mismatch:\n{dyn_out}\nvs\n{ref_out}"
        print("3. dynamic pyelf exec (--rt .pyelfz --mod rc5ref.pyelfz, isolated python3 -I): OK")

        # 4. Static link -> flat standalone .py (no otcc_rt.py, no rc5ref.py, no exec)
        flat_py = iso / "rc5_standalone.py"
        link_msg = run([
            sys.executable, str(PYELF), "link",
            "--rt", str(rt_elf), "--mod", str(mod_elf), "--main", str(main_py),
            "-o", str(flat_py),
        ]).strip()
        print("4.", link_msg)
        flat_src = flat_py.read_text(encoding="utf-8")
        assert "import otcc_rt" not in flat_src and "import rc5ref" not in flat_src
        # ROTL/ROTR were inlined by otcc_py -> gc-sections must drop both!
        assert "def ROTL(" not in flat_src and "def ROTR(" not in flat_src
        flat_out = run([sys.executable, "-I", str(flat_py)], cwd=iso, env=iso_env)
        assert flat_out == ref_out
        print("   flat standalone .py (ROTL/ROTR gc'd, zero imports of otcc_rt/rc5ref): OK")

        # 5. Static link -> PYELF1 executable (.pyelfz) & execute directly in memory
        app_elfz = iso / "rc5_test.pyelfz"
        exe_msg = run([
            sys.executable, str(PYELF), "link",
            "--rt", str(rt_elf), "--mod", str(mod_elf), "--main", str(main_py),
            "--exec-out", str(app_elfz), "-z",
        ]).strip()
        print("5.", exe_msg)
        exe_out = run([sys.executable, "-I", str(PYELF), "exec", str(app_elfz)], cwd=iso, env=iso_env)
        assert exe_out == ref_out
        print("   PYELF1 executable (.pyelfz) in-memory exec: OK")

        # 6. GC-sections proof: encrypt-only main must drop RC5_DECRYPT as well!
        enc_only_c = b'''#include <stdio.h>
#include "rc5ref.h"
int main(void) {
    unsigned char k[16]; WORD pt[2], ct[2]; int i;
    for (i = 0; i < 16; i++) k[i] = 0;
    pt[0] = 0; pt[1] = 0;
    RC5_SETUP(k); RC5_ENCRYPT(pt, ct);
    printf("%08x %08x\\n", ct[0], ct[1]);
    return 0;
}
'''
        enc_main_py = tmp / "enc_only.py"
        enc_main_py.write_text(
            run([sys.executable, str(OTCC), "--use-rt", "-I", str(RC5_DIR)], stdin_bytes=enc_only_c),
            encoding="utf-8",
        )
        enc_flat = iso / "enc_only_standalone.py"
        enc_msg = run([
            sys.executable, str(PYELF), "link",
            "--rt", str(rt_elf), "--mod", str(mod_elf), "--main", str(enc_main_py),
            "-o", str(enc_flat),
        ]).strip()
        enc_src = enc_flat.read_text(encoding="utf-8")
        assert "def RC5_DECRYPT(" not in enc_src, "gc-sections failed to drop unused RC5_DECRYPT!"
        enc_out = run([sys.executable, "-I", str(enc_flat)], cwd=iso, env=iso_env).strip()
        assert enc_out == "eedba521 6d8f4b15", f"unexpected encrypt-only output: {enc_out}"
        print(f"6. gc-sections encrypt-only ({enc_msg}; RC5_DECRYPT dropped): OK")

        # 7. --asan mode through PyELF (pack-rt --asan + pack-mod --asan + dynamic exec + static link)
        rt_asan = tmp / "otcc_rt_asan.py"
        mod_asan = tmp / "rc5ref_asan.py"
        main_asan = tmp / "rc5_test_asan.py"
        rt_asan.write_text(run([sys.executable, str(OTCC), "--emit-rt", "--asan"]), encoding="utf-8")
        mod_asan.write_text(
            run([sys.executable, str(OTCC), "--asan", "--mod", "rc5ref", "-I", str(RC5_DIR)], stdin_bytes=rc5_c),
            encoding="utf-8",
        )
        main_asan.write_text(
            run([sys.executable, str(OTCC), "--asan", "--use-rt", "-I", str(RC5_DIR)], stdin_bytes=main_c),
            encoding="utf-8",
        )
        rt_asan_elf = tmp / "otcc_rt_asan.pyelfz"
        mod_asan_elf = tmp / "rc5ref_asan.pyelfz"
        run([sys.executable, str(PYELF), "pack-rt", str(rt_asan), "-z", "-o", str(rt_asan_elf)])
        run([sys.executable, str(PYELF), "pack-mod", str(mod_asan), "--name", "rc5ref", "-z", "-o", str(mod_asan_elf)])
        asan_out = run(
            [sys.executable, "-I", str(PYELF), "exec", "--rt", str(rt_asan_elf), "--mod", str(mod_asan_elf), str(main_asan)],
            cwd=iso,
            env=iso_env,
        )
        assert asan_out == ref_out
        print("7. --asan PyELF dynamic exec (0 ASan/LSan errors): OK")

    print("ALL PYELF RC5 TESTS PASSED!")


if __name__ == "__main__":
    main()
