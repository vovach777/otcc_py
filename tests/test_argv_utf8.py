#!/usr/bin/env python3
"""Verify v8.4 non-ASCII / raw-byte argv, filenames (__fopen_r), and signed char vs gcc."""
import os, subprocess, sys, tempfile

ROOT = os.getcwd()
STAGE1 = os.path.join(ROOT, "otcc_py.py")

with tempfile.TemporaryDirectory() as td:
    # 1. argv_utf8.c: Cyrillic, Latin-1, invalid UTF-8 byte in argv + filenames
    c_argv = os.path.join(ROOT, "tests", "argv_utf8.c")
    bin_argv = os.path.join(td, "argv_utf8_gcc")
    py_argv = os.path.join(td, "argv_utf8.py")
    subprocess.run(["gcc", "-O2", "-w", c_argv, "-o", bin_argv], check=True)
    cp = subprocess.run([sys.executable, STAGE1, c_argv], capture_output=True, check=True)
    open(py_argv, "wb").write(cp.stdout)

    # Test 1a: argv with "Мой диск", "naïve", b"x\xff"
    args_a = ["Мой диск", "naïve", os.fsdecode(b"x\xff")]
    g_a = subprocess.run([bin_argv] + args_a, capture_output=True, check=True).stdout
    p_a = subprocess.run([sys.executable, py_argv] + args_a, capture_output=True, check=True)
    assert p_a.stdout == g_a and p_a.stderr == b"", f"argv mismatch:\ngcc={g_a!r}\npy ={p_a.stdout!r}"

    # Test 1b: open "Мой файл.txt" and b"bad\xff.bin" via argv[1]
    f_cyr = os.path.join(td, "Мой файл.txt")
    open(f_cyr, "wb").write(b"Privet, mir!\n")
    f_bad = os.path.join(os.fsencode(td), b"bad\xff.bin")
    open(f_bad, "wb").write(bytes([0, 1, 127, 128, 255]))

    # relative names (cwd=td): the output does not depend on where the temp dir is,
    # so a recorded gcc result is valid on another machine (sandbox/check_sandbox.py)
    for fpath in ["Мой файл.txt", os.fsdecode(b"bad\xff.bin")]:
        g_f = subprocess.run([bin_argv, fpath], cwd=td, capture_output=True, check=True).stdout
        p_f = subprocess.run([sys.executable, py_argv, fpath], cwd=td, capture_output=True, check=True)
        assert p_f.stdout == g_f and p_f.stderr == b"", f"file {fpath!r}:\ngcc={g_f!r}\npy ={p_f.stdout!r}"
        assert b"open=OK" in p_f.stdout, p_f.stdout
    print("   argv_utf8 (Cyrillic + naïve + raw 0xff argv & files) == gcc ok")

    # 2. char_sign.c: signed char consistency across locals, char*, unsigned char*, string literals, argv
    c_cs = os.path.join(ROOT, "tests", "char_sign.c")
    bin_cs = os.path.join(td, "char_sign_gcc")
    py_cs = os.path.join(td, "char_sign.py")
    subprocess.run(["gcc", "-O2", "-w", c_cs, "-o", bin_cs], check=True)
    cp2 = subprocess.run([sys.executable, STAGE1, c_cs], capture_output=True, check=True)
    open(py_cs, "wb").write(cp2.stdout)

    g_cs = subprocess.run([bin_cs, "Мой"], capture_output=True, check=True).stdout
    p_cs = subprocess.run([sys.executable, py_cs, "Мой"], capture_output=True, check=True)
    assert p_cs.stdout == g_cs and p_cs.stderr == b"", f"char_sign mismatch:\ngcc={g_cs!r}\npy ={p_cs.stdout!r}"
    print("   char_sign (locals, char*, unsigned char*, literals, argv) == gcc ok")
