#!/usr/bin/env python3
"""Stress tests for v8.11 dynamic doubling buffers & symbol tables,
cross-checked against gcc and stage0 compiled with ASan + UBSan."""
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
COMPILER = ROOT / "otcc_py.py"
COMPILER_C = ROOT / "otcc_py.c"


def build_stage0_san(tmpdir):
    san_bin = os.path.join(tmpdir, "stage0_san")
    r = subprocess.run(
        [
            "gcc",
            "-O1",
            "-g",
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
            str(COMPILER_C),
            "-o",
            san_bin,
        ],
        input=b"",
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    assert r.returncode == 0, f"stage0_san build failed: {r.stderr.decode()}"
    return san_bin


def check_program(name, src_bytes, tmpdir, san_bin, extra_args=None, check_py_compiler=True):
    c_path = os.path.join(tmpdir, f"{name}.c")
    bin_path = os.path.join(tmpdir, f"{name}_gcc")
    py_path = os.path.join(tmpdir, f"{name}.py")
    with open(c_path, "wb") as f:
        f.write(src_bytes)

    # 1. Reference gcc build & run
    gcc_cmd = ["gcc", "-O2", "-fno-strict-aliasing", "-w"]
    if extra_args:
        for a in extra_args:
            if a.startswith("-I") or a.startswith("-D"):
                gcc_cmd.append(a)
    gcc_cmd.extend([c_path, "-o", bin_path])
    rg = subprocess.run(gcc_cmd, input=b"", stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert rg.returncode == 0, f"{name}: gcc compile failed: {rg.stderr.decode()}"
    go = subprocess.run([bin_path], input=b"", stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert go.returncode == 0, f"{name}: gcc run failed: {go.stderr.decode()}"

    # 2. stage0_san (ASan + UBSan) compile
    san_cmd = [san_bin, "--src", f"{name}.c"]
    if extra_args:
        san_cmd.extend(extra_args)
    rs = subprocess.run(san_cmd, input=src_bytes, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert rs.returncode == 0, f"{name}: stage0_san failed: {rs.stderr.decode()}"
    assert not rs.stderr, f"{name}: stage0_san stderr: {rs.stderr.decode()}"

    # 3. otcc_py.py compile (when enabled, must match stage0_san byte-for-byte!)
    if check_py_compiler:
        py_cmd = [sys.executable, str(COMPILER), "--src", f"{name}.c"]
        if extra_args:
            py_cmd.extend(extra_args)
        rp = subprocess.run(py_cmd, input=src_bytes, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert rp.returncode == 0, f"{name}: otcc_py.py failed: {rp.stderr.decode()}"
        assert rp.stdout == rs.stdout, f"{name}: otcc_py.py output != stage0_san output"

    with open(py_path, "wb") as f:
        f.write(rs.stdout)
    env = dict(os.environ, OTCC_LSAN="0")
    po = subprocess.run(
        [sys.executable, py_path],
        input=b"",
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=env,
    )
    assert po.returncode == 0, f"{name}: py run failed: {po.stderr.decode()}"
    assert po.stdout == go.stdout, (
        f"{name}: output mismatch:\ngcc={go.stdout!r}\npy={po.stdout!r}"
    )


def test_1mb_source(tmpdir, san_bin):
    # >1.05 MB source: one huge function (70,000 statements, >420,000 tokens, >70,000 lmap entries)
    # plus 200 helper functions.
    lines = ["#include <stdio.h>\n"]
    for i in range(200):
        lines.append(f"int h_{i}(int x) {{ return x + {i}; }}\n")
    lines.append("int big_fn(int k) {\n    int s = 0;\n")
    lines.append("    s = s + k;\n" * 70000)
    lines.append("    return s;\n}\n")
    lines.append(
        'int main(void) {\n'
        '    printf("%d %d\\n", big_fn(3), h_199(1));\n'
        '    return 0;\n'
        '}\n'
    )
    src_bytes = "".join(lines).encode("utf-8")
    assert len(src_bytes) > 1_000_000, f"expected >1MB source, got {len(src_bytes)}"
    check_program("big_1mb", src_bytes, tmpdir, san_bin, check_py_compiler=True)


def test_256kb_header(tmpdir, san_bin):
    hdr_path = os.path.join(tmpdir, "pad.h")
    pad = "/* " + ("x" * 265000) + " */\nint last_decl = 12345;\nint from_hdr(void) { return last_decl + 7; }\n"
    with open(hdr_path, "w", encoding="utf-8") as f:
        f.write(pad)
    src = (
        '#include <stdio.h>\n'
        '#include "pad.h"\n'
        'int main(void) {\n'
        '    printf("%d %d\\n", last_decl, from_hdr());\n'
        '    return 0;\n'
        '}\n'
    ).encode("utf-8")
    check_program("big_hdr", src, tmpdir, san_bin, extra_args=[f"-I{tmpdir}"], check_py_compiler=True)


def make_sym_src(n):
    parts = ["#include <stdio.h>\n"]
    for i in range(n):
        parts.append(f"#define M_{i} ({i})\n")
    for i in range(n):
        parts.append(f"int g_{i} = {i};\n")
    for i in range(n):
        parts.append(f"int f_{i}(void) {{ return g_{i} + M_{i}; }}\n")
    parts.append("int many_locals(void) {\n")
    for i in range(n):
        parts.append(f"    int v_{i} = {i};\n")
    parts.append(f"    return v_0 + v_{n // 2} + v_{n - 1};\n}}\n")
    parts.append(
        'int main(void) {\n'
        f'    printf("%d %d %d %d\\n", f_0(), f_{n // 2}(), f_{n - 1}(), many_locals());\n'
        '    return 0;\n'
        '}\n'
    )
    return "".join(parts).encode("utf-8")


def test_many_symbols(tmpdir, san_bin):
    # 600 > 512 initial cap: exercises dynamic doubling of mac/glb/fn/loc/floc/cname/nn_loc
    # in BOTH stage0_san and otcc_py.py (normal & --compact).
    src_600 = make_sym_src(600)
    check_program("sym_600", src_600, tmpdir, san_bin, check_py_compiler=True)
    check_program("sym_600_compact", src_600, tmpdir, san_bin, extra_args=["--compact"], check_py_compiler=True)

    # 2000 of each (4x initial cap): full stress under stage0_san (ASan+UBSan) == gcc (normal & --compact).
    src_2000 = make_sym_src(2000)
    check_program("sym_2000", src_2000, tmpdir, san_bin, check_py_compiler=False)
    check_program("sym_2000_compact", src_2000, tmpdir, san_bin, extra_args=["--compact"], check_py_compiler=False)


def test_stage0_san_self_compile(san_bin):
    compiler_src = COMPILER_C.read_bytes()
    compiler_py = COMPILER.read_bytes()
    r = subprocess.run(
        [san_bin],
        input=compiler_src,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    assert r.returncode == 0, f"stage0_san self-compile failed: {r.stderr.decode()}"
    assert not r.stderr, f"stage0_san self-compile stderr: {r.stderr.decode()}"
    assert r.stdout == compiler_py, "stage0_san self-compile output != otcc_py.py"


def main():
    with tempfile.TemporaryDirectory() as td:
        san_bin = build_stage0_san(td)
        test_stage0_san_self_compile(san_bin)
        test_1mb_source(td, san_bin)
        test_256kb_header(td, san_bin)
        test_many_symbols(td, san_bin)
    print("   test_dynamic_buffers: >1MB src, >256KB hdr, 600/2000 glb/fn/mac/loc (+compact), stage0 ASan+UBSan ok")


if __name__ == "__main__":
    main()
