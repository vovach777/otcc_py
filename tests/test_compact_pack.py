"""Tests for --compact (standalone & modular tree-shaking) and tools/pack_py.py."""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")
PACK = os.path.join(ROOT, "tools", "pack_py.py")


def compile_src(src_bytes, flags):
    return subprocess.run(
        [sys.executable, OTCC] + flags,
        input=src_bytes, capture_output=True, check=True,
    ).stdout


def pack_src(py_bytes):
    return subprocess.run(
        [sys.executable, PACK],
        input=py_bytes, capture_output=True, check=True,
    ).stdout


def main():
    with tempfile.TemporaryDirectory() as td:
        # 1. Dead-function elimination (standalone) + unused runtime elimination
        dead_c = b"""
#include <stdio.h>
int dead_helper(int x) { return x * 3 + 1; }
int dead_uses_malloc(int n) {
    int *p = malloc(n);
    p[0] = dead_helper(n);
    free(p);
    return 0;
}
int live_helper(int x) { return x + 10; }
int main() {
    printf("%d\\n", live_helper(32));
    return 0;
}
"""
        comp = compile_src(dead_c, ["--compact"])
        ctext = comp.decode()
        assert "def dead_helper(" not in ctext, "dead_helper should be pruned"
        assert "def dead_uses_malloc(" not in ctext, "dead_uses_malloc should be pruned"
        assert "def _malloc(" not in ctext, "unused _malloc should be pruned"
        assert "_LMAP" not in ctext and "_LIVE" not in ctext and "_run_main" not in ctext
        p = os.path.join(td, "dead.py")
        with open(p, "wb") as f:
            f.write(comp)
        r = subprocess.run([sys.executable, p], input=b"", capture_output=True, check=True)
        assert r.stdout == b"42\n" and r.stderr == b""

        # 2. Dead static-function elimination in --mod --compact (non-static preserved)
        mod_c = b"""
static int dead_stat(int x) { return x + 99; }
static int live_stat(int x) { return x * 2; }
int exported_fn(int x) { return live_stat(x) + 1; }
"""
        mcomp = compile_src(mod_c, ["--mod", "mtest", "--compact"]).decode()
        assert "def dead_stat(" not in mcomp, "dead static should be pruned in --mod --compact"
        assert "def live_stat(" in mcomp and "def exported_fn(" in mcomp

        # 3. test_semantics.c & test_types.c in --compact == gcc
        for t in ("test_semantics", "test_types"):
            c_path = os.path.join(ROOT, "tests", t + ".c")
            gbin = os.path.join(td, t + "_gcc")
            subprocess.run(["gcc", "-O2", c_path, "-o", gbin], check=True)
            gout = subprocess.run([gbin], input=b"", capture_output=True, check=True).stdout
            py = compile_src(open(c_path, "rb").read(), ["--compact"])
            pp = os.path.join(td, t + "_c.py")
            with open(pp, "wb") as f:
                f.write(py)
            pout = subprocess.run([sys.executable, pp], input=b"", capture_output=True, check=True).stdout
            assert gout == pout, f"{t} --compact mismatch"

        # 4. palic89_typed & palic89_codec in --compact AND packed == gcc on photo128.ppm
        img = os.path.join(ROOT, "tests", "data", "photo128.ppm")
        img_bytes = open(img, "rb").read()
        for cname, cpath, enc_arg, dec_arg in [
            ("p89t", os.path.join(ROOT, "examples", "palic89", "palic89_typed.c"), [], []),
            ("p89c", os.path.join(ROOT, "examples", "palic89", "palic89_codec.c"), ["c"], ["d"]),
        ]:
            gbin = os.path.join(td, cname + "_gcc")
            subprocess.run(["gcc", "-O2", "-w", cpath, "-o", gbin], check=True)
            g_enc = subprocess.run([gbin] + enc_arg, input=img_bytes, capture_output=True, check=True).stdout

            py_c = compile_src(open(cpath, "rb").read(), ["--compact"])
            py_p = pack_src(py_c)
            for tag, code in [("compact", py_c), ("packed", py_p)]:
                pp = os.path.join(td, f"{cname}_{tag}.py")
                with open(pp, "wb") as f:
                    f.write(code)
                p_enc = subprocess.run([sys.executable, pp] + enc_arg, input=img_bytes, capture_output=True, check=True).stdout
                assert p_enc == g_enc, f"{cname} {tag} stream != gcc"
                p_dec = subprocess.run([sys.executable, pp] + dec_arg, input=p_enc, capture_output=True, check=True).stdout
                assert p_dec == img_bytes, f"{cname} {tag} decode != original"

        # 5. Modular pyr53: --compact AND packed (all 4 modules packed!) == gcc
        pdir = os.path.join(ROOT, "examples", "pyr53")
        gbin = os.path.join(td, "pyr53_gcc")
        subprocess.run([
            "gcc", "-O2",
            os.path.join(pdir, "fse4_mini.c"),
            os.path.join(pdir, "xf16_scalar.c"),
            os.path.join(pdir, "pyr53_scalar.c"),
            "-o", gbin,
        ], check=True)
        g_p53 = subprocess.run([gbin], input=img_bytes, capture_output=True, check=True).stdout

        mdir = os.path.join(td, "pyr53_pack")
        os.makedirs(mdir)
        rt_py = subprocess.run([sys.executable, OTCC, "--emit-rt", "--no-asan"], capture_output=True, check=True).stdout
        fse_py = compile_src(open(os.path.join(pdir, "fse4_mini.c"), "rb").read(), ["--mod", "fse4_mini", "--compact", "-I", pdir])
        xf_py = compile_src(open(os.path.join(pdir, "xf16_scalar.c"), "rb").read(), ["--mod", "xf16_scalar", "--compact", "-I", pdir])
        main_py = compile_src(open(os.path.join(pdir, "pyr53_scalar.c"), "rb").read(), ["--use-rt", "--compact", "-I", pdir])

        for fname, raw in [
            ("otcc_rt.py", rt_py),
            ("fse4_mini.py", fse_py),
            ("xf16_scalar.py", xf_py),
            ("pyr53_scalar.py", main_py),
        ]:
            with open(os.path.join(mdir, fname), "wb") as f:
                f.write(pack_src(raw))

        p_p53 = subprocess.run([sys.executable, os.path.join(mdir, "pyr53_scalar.py")], cwd=mdir, input=img_bytes, capture_output=True, check=True).stdout
        assert p_p53 == g_p53, "modular packed pyr53 stream != gcc"
        p_dec = subprocess.run([sys.executable, os.path.join(mdir, "pyr53_scalar.py")], cwd=mdir, input=p_p53, capture_output=True, check=True).stdout
        assert p_dec == img_bytes, "modular packed pyr53 decode != original"

        # 6. Packed normal build preserves C file:line diagnostics
        crash_c = b"int div(int a, int b) { return a / b; }\nint main() { return div(1, 0); }\n"
        crash_py = compile_src(crash_c, ["--src", "crash.c"])
        crash_pk = pack_src(crash_py)
        cp = os.path.join(td, "crash_pk.py")
        with open(cp, "wb") as f:
            f.write(crash_pk)
        rc = subprocess.run([sys.executable, cp], input=b"", capture_output=True)
        assert rc.returncode == 1 and b"crash.c:1: in div(): runtime error: integer division by zero" in rc.stderr, (rc.returncode, rc.stderr)

        # 7. Self-hosting under --compact: otcc_py --compact compiles otcc_py.c -> identical otcc_py.py!
        otcc_c = open(os.path.join(ROOT, "otcc_py.c"), "rb").read()
        otcc_comp = compile_src(otcc_c, ["--compact"])
        ocp = os.path.join(td, "otcc_compact.py")
        with open(ocp, "wb") as f:
            f.write(otcc_comp)
        rebuilt = subprocess.run([sys.executable, ocp], input=otcc_c, capture_output=True, check=True).stdout
        assert rebuilt == open(OTCC, "rb").read(), "compact otcc_py failed self-hosting check"

    print("compact + pack_py: all checks passed")


if __name__ == "__main__":
    main()
