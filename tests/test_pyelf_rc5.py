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
CC = ROOT / "tools" / "otcc_cc.py"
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


        # 8. TCC-style -c (.o ET_REL) + static link -> PyELF exec & .py
        tcc_dir = tmp / "tcc_workflow"
        tcc_dir.mkdir()
        rc5ref_o = tcc_dir / "rc5ref.o"
        rc5test_o = tcc_dir / "rc5_test.o"
        rc5_static = tcc_dir / "rc5_static"
        rc5_static_py = tcc_dir / "rc5_static.py"
        run([sys.executable, str(CC), "-c", str(RC5_DIR / "rc5ref.c"), "-o", str(rc5ref_o)])
        run([sys.executable, str(CC), "-c", "-I", str(RC5_DIR), str(RC5_DIR / "rc5_test.c"), "-o", str(rc5test_o)])
        run([sys.executable, str(CC), str(rc5test_o), str(rc5ref_o), "-o", str(rc5_static)])
        run([sys.executable, str(CC), str(rc5test_o), str(rc5ref_o), "-o", str(rc5_static_py)])
        assert run([sys.executable, "-I", str(PYELF), "exec", str(rc5_static)], env=iso_env) == ref_out
        assert run([sys.executable, "-I", str(rc5_static_py)], env=iso_env) == ref_out
        print(f"8. otcc_cc -c (.o) + static link (rc5ref.o={rc5ref_o.stat().st_size}B, rc5_test.o={rc5test_o.stat().st_size}B, rc5_static={rc5_static.stat().st_size}B): OK")

        # 9. TCC-style -shared -fPIC (.so ET_DYN, both direct .c and 2-step .o -> .so) + -L -l -Wl,-rpath
        libdir = tcc_dir / "lib"
        libdir.mkdir()
        lib_so = libdir / "librc5ref.so"
        # 2-step build: .o -> .so
        run([sys.executable, str(CC), "-shared", str(rc5ref_o), "-o", str(lib_so)])
        rc5_dyn = tcc_dir / "rc5_dyn"
        run([
            sys.executable, str(CC), "-I", str(RC5_DIR), str(RC5_DIR / "rc5_test.c"),
            f"-L{libdir}", "-lrc5ref", f"-Wl,-rpath,{libdir}", "-o", str(rc5_dyn),
        ])
        dyn_info = run([sys.executable, str(PYELF), "info", str(rc5_dyn)])
        assert "DT_NEEDED: ['librc5ref.so']" in dyn_info
        assert f"DT_RPATH: ['{libdir}']" in dyn_info
        # Verify rc5_dyn does NOT embed RC5_ENCRYPT / RC5_DECRYPT / RC5_SETUP
        import importlib.util
        spec = importlib.util.spec_from_file_location("pyelf_mod", str(PYELF))
        pyelf_mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(pyelf_mod)
        dyn_obj = pyelf_mod.load_pyelf(rc5_dyn)
        dyn_bodies = "\n".join(s["body"] for s in dyn_obj["sections"])
        assert "def RC5_ENCRYPT(" not in dyn_bodies and "def RC5_SETUP(" not in dyn_bodies
        assert run([sys.executable, "-I", str(PYELF), "exec", str(rc5_dyn)], env=iso_env) == ref_out
        print(f"9. otcc_cc -shared (.o->.so) + -L -l -Wl,-rpath (librc5ref.so={lib_so.stat().st_size}B, rc5_dyn={rc5_dyn.stat().st_size}B, DT_NEEDED verified): OK")

        # 10. Dynamic loading proof: missing .so -> exit 127; PYELF_LIBRARY_PATH without rpath -> OK
        lib_bak = libdir / "librc5ref.so.bak"
        lib_so.rename(lib_bak)
        r_miss = subprocess.run([sys.executable, "-I", str(PYELF), "exec", str(rc5_dyn)], env=iso_env, capture_output=True, text=True)
        assert r_miss.returncode == 127 and "cannot open shared object file" in r_miss.stderr, f"unexpected: {r_miss.returncode} {r_miss.stderr}"
        lib_bak.rename(lib_so)
        rc5_nopath = tcc_dir / "rc5_nopath"
        run([sys.executable, str(CC), "-I", str(RC5_DIR), str(RC5_DIR / "rc5_test.c"), f"-L{libdir}", "-lrc5ref", "-o", str(rc5_nopath)])
        r_no_lp = subprocess.run([sys.executable, "-I", str(PYELF), "exec", str(rc5_nopath)], env=iso_env, capture_output=True, text=True)
        assert r_no_lp.returncode == 127
        env_lp = dict(iso_env, PYELF_LIBRARY_PATH=str(libdir))
        assert run([sys.executable, "-I", str(PYELF), "exec", str(rc5_nopath)], env=env_lp) == ref_out
        print("10. missing .so -> exit 127 + PYELF_LIBRARY_PATH fallback: OK")

        # 11. Hot-swap .so without relinking rc5_dyn
        mod_c = tcc_dir / "rc5ref_mod.c"
        mod_c.write_text(
            (RC5_DIR / "rc5ref.c").read_text(encoding="utf-8").replace(
                "ct[0] = A; ct[1] = B;", "ct[0] = A ^ 0xdeadbeefu; ct[1] = B;"
            ),
            encoding="utf-8",
        )
        run([sys.executable, str(CC), "-shared", "-fPIC", str(mod_c), "-o", str(lib_so)])
        swap_out = run([sys.executable, "-I", str(PYELF), "exec", str(rc5_dyn)], env=iso_env)
        assert swap_out != ref_out and "match=0" in swap_out
        # Restore original .so
        run([sys.executable, str(CC), "-shared", "-fPIC", str(RC5_DIR / "rc5ref.c"), "-o", str(lib_so)])
        assert run([sys.executable, "-I", str(PYELF), "exec", str(rc5_dyn)], env=iso_env) == ref_out
        print("11. hot-swap librc5ref.so without relinking rc5_dyn: OK")

        # 12. TCC-style -run (with .so and with direct .c)
        assert run([sys.executable, str(CC), "-I", str(RC5_DIR), f"-L{libdir}", "-lrc5ref", "-run", str(RC5_DIR / "rc5_test.c")]) == ref_out
        assert run([sys.executable, str(CC), "-I", str(RC5_DIR), str(RC5_DIR / "rc5ref.c"), "-run", str(RC5_DIR / "rc5_test.c")]) == ref_out
        print("12. otcc_cc -run (with -L -l .so and direct .c): OK")

        # 13. -fsanitize=address with -shared + -L -l
        lib_asan = libdir / "librc5ref_asan.so"
        rc5_asan = tcc_dir / "rc5_asan"
        run([sys.executable, str(CC), "-shared", "-fPIC", "-fsanitize=address", str(RC5_DIR / "rc5ref.c"), "-o", str(lib_asan)])
        run([sys.executable, str(CC), "-fsanitize=address", "-I", str(RC5_DIR), str(RC5_DIR / "rc5_test.c"),
             f"-L{libdir}", "-lrc5ref_asan", f"-Wl,-rpath,{libdir}", "-o", str(rc5_asan)])
        assert run([sys.executable, "-I", str(PYELF), "exec", str(rc5_asan)], env=iso_env) == ref_out
        print("13. otcc_cc -fsanitize=address + -shared .so (0 ASan/LSan errors): OK")


        # 14. TCC/GCC-style -S (readable Python "assembly" to file and stdout -o -)
        s_out = run([sys.executable, str(CC), "-S", str(RC5_DIR / "rc5ref.c"), "-o", "-"])
        assert "def RC5_ENCRYPT(pt, ct):" in s_out and "_LMAP =" in s_out
        s_file = tcc_dir / "rc5ref_s.py"
        run([sys.executable, str(CC), "-S", str(RC5_DIR / "rc5ref.c"), "-o", str(s_file)])
        assert s_file.read_text(encoding="utf-8") == s_out
        print("14. otcc_cc -S (readable Python output + -o -): OK")


        # 15. Unified LibPy (libpy.so) + otcc_py --use-libpy + cross-compiler PCC -> otcc_py .so
        import libpy as _libpy_pkg
        libpy_dir = Path(_libpy_pkg.__file__).resolve().parent
        if libpy_dir.is_dir():
            libpy_so = libdir / "libpy.so"
            run([sys.executable, str(PYELF), "pack-libpy", str(libpy_dir), "-z", "-o", str(libpy_so)])
            rc5_otcc_lp = tcc_dir / "rc5_otcc_libpy"
            run([
                sys.executable, str(CC), "--use-libpy", "-I", str(RC5_DIR), str(RC5_DIR / "rc5_test.c"),
                f"-L{libdir}", "-lrc5ref", f"-Wl,-rpath,{libdir}", "-o", str(rc5_otcc_lp),
            ])
            lp_info = run([sys.executable, str(PYELF), "info", str(rc5_otcc_lp)])
            assert "DT_NEEDED: ['libpy.so', 'librc5ref.so']" in lp_info
            assert run([sys.executable, "-I", str(PYELF), "exec", str(rc5_otcc_lp)], env=iso_env, cwd=tcc_dir) == ref_out
            print(f"15. unified libpy.so ({libpy_so.stat().st_size}B) + otcc_py --use-libpy (rc5_otcc_libpy={rc5_otcc_lp.stat().st_size}B): OK")

            pcc_cc0 = ROOT.parent / "pcc" / "cc" / "ccom" / "python-unknown-linux-cc0"
            if not pcc_cc0.is_file():
                pcc_cc0 = ROOT.parent / "pcc" / "cc" / "ccom" / "python-unknown-linux-cc0.exe"
            pcc_gen = ROOT.parent / "pcc" / "cc2.python.exe"
            if pcc_cc0.is_file() and pcc_gen.is_file() and shutil.which("gcc"):
                c_src = (RC5_DIR / "rc5_test.c").read_text(encoding="utf-8")
                c_src = c_src.replace("#include <stdio.h>", "int printf(const char *, ...);")
                c_src = c_src.replace(
                    '#include "rc5ref.h"',
                    "typedef unsigned int WORD;\n"
                    "void RC5_SETUP(unsigned char *K);\n"
                    "void RC5_ENCRYPT(WORD *pt, WORD *ct);\n"
                    "void RC5_DECRYPT(WORD *ct, WORD *pt);",
                )
                pp = run(["gcc", "-E", "-P", "-x", "c", "-"], stdin_bytes=c_src.encode("utf-8"))
                ir = run([str(pcc_cc0)], stdin_bytes=pp.encode("utf-8"))
                ir_p = tcc_dir / "pcc_rc5.ir"
                ir_p.write_text(ir, encoding="utf-8")
                pcc_py_p = tcc_dir / "pcc_rc5_test.py"
                pcc_py_p.write_text(run([str(pcc_gen), "-use-libpy", str(ir_p)]), encoding="utf-8")
                rc5_pcc_lp = tcc_dir / "rc5_pcc_libpy"
                run([
                    sys.executable, str(PYELF), "pack-exec", str(pcc_py_p),
                    "--needed", "libpy.so", "--needed", "librc5ref.so",
                    "--rpath", str(libdir), "--sym-prefix", "_", "-z", "-o", str(rc5_pcc_lp),
                ])
                assert run([sys.executable, "-I", str(PYELF), "exec", str(rc5_pcc_lp)], env=iso_env, cwd=tcc_dir) == ref_out
                print(f"16. cross-compiler PCC (-use-libpy) -> otcc_py librc5ref.so via shared libpy.so ({rc5_pcc_lp.stat().st_size}B): OK")

    print("ALL PYELF RC5 TESTS PASSED!")


if __name__ == "__main__":
    main()
