#!/usr/bin/env python3
"""Verify v7/v8 diagnostics, dialect rules, C89 sizeof unary, and --trap (tests/diag/*)."""
import os, subprocess, sys, tempfile

ROOT = os.getcwd()
STAGE1 = os.path.join(ROOT, "otcc_py.py")
DIAG = os.path.join(ROOT, "tests", "diag")

GCC_MATCH_TESTS = [
    "addr_of_local.c",
    "casts.c",
    "local_array.c",
    "sizeof_expr.c",
    "sizeof_unary.c",
    "unsigned_mem_wrap.c",
    "u32_arith.c",
]

COMPILE_ERR_TESTS = [
    ("unsigned_locals.c", ["unsigned_locals.c:3: error: unsigned scalar 'a'"]),
    ("mixed_compare.c", [
        "mixed_compare.c:3: error: unsigned scalar 'b'",
        "mixed_compare.c:5: error: mixed signed/unsigned comparison",
    ]),
]

RUNTIME_ERR_TESTS = [
    ("stack_uar.c", "stack_uar.c:10: in main(): runtime error: use-after-free"),
    ("unsigned_mem_trap.c", "unsigned_mem_trap.c:5: in main(): runtime error: value out of range for typed memory"),
]

TRAP_ERR_TESTS = [
    ("trap_add.c", "trap_add.c:4: in main(): runtime error: signed integer overflow"),
    ("trap_mul.c", "trap_mul.c:1: in f(): runtime error: signed integer overflow"),
    ("trap_shl.c", "trap_shl.c:4: in main(): runtime error: signed integer overflow"),
    ("trap_inc.c", "trap_inc.c:5: in main(): runtime error: signed integer overflow"),
    ("trap_shl_neg.c", "trap_shl_neg.c:4: in main(): runtime error: left shift of negative value"),
    ("trap_sh_exp.c", "trap_sh_exp.c:4: in main(): runtime error: shift exponent out of range"),
]

with tempfile.TemporaryDirectory() as td:
    for name in GCC_MATCH_TESTS:
        cpath = os.path.join(DIAG, name)
        binpath = os.path.join(td, name + ".bin")
        pypath = os.path.join(td, name + ".py")
        subprocess.run(["gcc", "-O2", "-w", cpath, "-o", binpath], check=True)
        g = subprocess.run([binpath], capture_output=True, text=True, check=True)
        cp = subprocess.run([sys.executable, STAGE1, "--src", name],
                            input=open(cpath).read(), capture_output=True, text=True)
        assert cp.returncode == 0, f"{name} compile failed: {cp.stderr}"
        assert cp.stderr == "", f"{name} unexpected compiler stderr: {cp.stderr}"
        open(pypath, "w").write(cp.stdout)
        r = subprocess.run([sys.executable, pypath], capture_output=True, text=True)
        assert r.returncode == 0, f"{name} runtime failed: {r.stderr}"
        assert r.stderr == "", f"{name} unexpected runtime stderr: {r.stderr}"
        assert r.stdout == g.stdout, f"{name} mismatch:\ngcc={g.stdout!r}\npy ={r.stdout!r}"
        print(f"   {name} == gcc ok")

    for name, needles in COMPILE_ERR_TESTS:
        cpath = os.path.join(DIAG, name)
        cp = subprocess.run([sys.executable, STAGE1, "--src", name],
                            input=open(cpath).read(), capture_output=True, text=True)
        assert cp.returncode != 0, f"{name}: expected compile error, got rc=0"
        for needle in needles:
            assert needle in cp.stderr, f"{name}: missing {needle!r} in stderr:\n{cp.stderr}"
        print(f"   {name} compile error ok")

    for name, needle in RUNTIME_ERR_TESTS:
        cpath = os.path.join(DIAG, name)
        pypath = os.path.join(td, name + ".py")
        cp = subprocess.run([sys.executable, STAGE1, "--src", name],
                            input=open(cpath).read(), capture_output=True, text=True)
        assert cp.returncode == 0, f"{name} compile failed: {cp.stderr}"
        open(pypath, "w").write(cp.stdout)
        r = subprocess.run([sys.executable, pypath], capture_output=True, text=True)
        assert r.returncode != 0, f"{name}: expected runtime error, got rc=0"
        assert needle in r.stderr, f"{name}: missing {needle!r} in stderr:\n{r.stderr}"
        print(f"   {name} runtime error ok")

    # trap_ok.c: matches gcc both plain and with --trap
    cpath = os.path.join(DIAG, "trap_ok.c")
    binpath = os.path.join(td, "trap_ok.bin")
    subprocess.run(["gcc", "-O2", "-w", cpath, "-o", binpath], check=True)
    g_ok = subprocess.run([binpath], capture_output=True, text=True, check=True).stdout
    for flags in ([], ["--trap"]):
        cp = subprocess.run([sys.executable, STAGE1, "--src", "trap_ok.c"] + flags,
                            input=open(cpath).read(), capture_output=True, text=True, check=True)
        pypath = os.path.join(td, "trap_ok.py")
        open(pypath, "w").write(cp.stdout)
        r = subprocess.run([sys.executable, pypath], capture_output=True, text=True, check=True)
        assert r.stdout == g_ok and r.stderr == "", f"trap_ok {flags}: {r.stdout!r} != {g_ok!r}"
    print("   trap_ok.c (plain + --trap) == gcc ok")

    # trap_add/mul/shl/inc: plain exits 0 (bigint), --trap traps at exact C line
    for name, needle in TRAP_ERR_TESTS:
        cpath = os.path.join(DIAG, name)
        csrc = open(cpath).read()
        cp0 = subprocess.run([sys.executable, STAGE1, "--src", name],
                             input=csrc, capture_output=True, text=True, check=True)
        py0 = os.path.join(td, name + ".0.py")
        open(py0, "w").write(cp0.stdout)
        r0 = subprocess.run([sys.executable, py0], capture_output=True, text=True)
        assert r0.returncode == 0, f"{name} plain failed: {r0.stderr}"

        cp1 = subprocess.run([sys.executable, STAGE1, "--trap", "--src", name],
                             input=csrc, capture_output=True, text=True, check=True)
        py1 = os.path.join(td, name + ".1.py")
        open(py1, "w").write(cp1.stdout)
        r1 = subprocess.run([sys.executable, py1], capture_output=True, text=True)
        assert r1.returncode == 1, f"{name} --trap expected rc=1, got {r1.returncode}"
        assert needle in r1.stderr, f"{name} --trap: missing {needle!r} in stderr:\n{r1.stderr}"
        print(f"   {name} --trap ok")

    # Extra dialect checks: long long compile error + division by zero C runtime error
    cp_ll = subprocess.run([sys.executable, STAGE1, "--src", "ll.c"],
                           input="int main() {\nlong long x;\nreturn 0;\n}\n",
                           capture_output=True, text=True)
    assert cp_ll.returncode != 0 and "ll.c:2: error: long long is not supported" in cp_ll.stderr, cp_ll.stderr

    cp_div = subprocess.run([sys.executable, STAGE1, "--src", "div0.c"],
                            input="int f(int a, int b) {\nreturn a / b;\n}\nint main() {\nreturn f(10, 0);\n}\n",
                            capture_output=True, text=True)
    assert cp_div.returncode == 0, cp_div.stderr
    div_py = os.path.join(td, "div0.py")
    open(div_py, "w").write(cp_div.stdout)
    r_div = subprocess.run([sys.executable, div_py], capture_output=True, text=True)
    assert r_div.returncode != 0 and "div0.c:2: in f(): runtime error: integer division by zero" in r_div.stderr, r_div.stderr
    print("   long long + div0 diagnostics ok")

    # v8.2/v8.3: unsequenced warnings (var mod/access by default; double-call under --pedantic)
    c_fp = open(os.path.join(DIAG, "fp.c")).read()
    r_fp0 = subprocess.run([sys.executable, STAGE1, "--Werror", "--src", "fp.c"], input=c_fp, capture_output=True, text=True)
    assert r_fp0.returncode == 0 and r_fp0.stderr == "", r_fp0.stderr
    r_fp1 = subprocess.run([sys.executable, STAGE1, "--pedantic", "--src", "fp.c"], input=c_fp, capture_output=True, text=True)
    assert r_fp1.returncode == 0 and r_fp1.stderr.count("called twice") == 2, r_fp1.stderr

    c_uc = open(os.path.join(DIAG, "unseq_call.c")).read()
    r_u0 = subprocess.run([sys.executable, STAGE1, "--src", "unseq_call.c"], input=c_uc, capture_output=True, text=True)
    assert r_u0.returncode == 0 and r_u0.stderr == "", r_u0.stderr
    r_w = subprocess.run([sys.executable, STAGE1, "--pedantic", "--src", "unseq_call.c"], input=c_uc, capture_output=True, text=True)
    assert r_w.returncode == 0 and "unseq_call.c:4: warning: unsequenced side effects: 'in_u8' called twice" in r_w.stderr, r_w.stderr
    r_e = subprocess.run([sys.executable, STAGE1, "--pedantic", "--Werror", "--src", "unseq_call.c"], input=c_uc, capture_output=True, text=True)
    assert r_e.returncode == 1 and "unseq_call.c:4: error: unsequenced side effects: 'in_u8' called twice" in r_e.stderr, r_e.stderr

    c_uv = open(os.path.join(DIAG, "unseq_var.c")).read()
    r_w2 = subprocess.run([sys.executable, STAGE1, "--src", "unseq_var.c"], input=c_uv, capture_output=True, text=True)
    assert r_w2.returncode == 0 and "unseq_var.c:4: warning: unsequenced modification and access to 'i'" in r_w2.stderr and "unseq_var.c:5: warning: unsequenced modification and access to 'i'" in r_w2.stderr, r_w2.stderr
    r_e2 = subprocess.run([sys.executable, STAGE1, "--Werror", "--src", "unseq_var.c"], input=c_uv, capture_output=True, text=True)
    assert r_e2.returncode == 1, r_e2.stderr

    c_ok = open(os.path.join(DIAG, "unseq_ok.c")).read()
    r_ok = subprocess.run([sys.executable, STAGE1, "--pedantic", "--Werror", "--src", "unseq_ok.c"], input=c_ok, capture_output=True, text=True)
    assert r_ok.returncode == 0 and r_ok.stderr == "", r_ok.stderr
    print("   unsequenced warnings + --pedantic + --Werror ok")

    # v8.2: CLI -D / -U / -I / unknown option
    c_pp = os.path.join(DIAG, "cli_pp.c")
    for flags, exp in [
        ([], "7 0\n"),
        (["-DN=1023"], "1023 0\n"),
        (["-D", "N=1023", "-DFLAG"], "1023 1\n"),
        (["-DN=1023", "-DFLAG", "-UFLAG"], "1023 0\n"),
    ]:
        cp = subprocess.run([sys.executable, STAGE1] + flags + [c_pp], capture_output=True, text=True, check=True)
        pyp = os.path.join(td, "cli_pp.py")
        open(pyp, "w").write(cp.stdout)
        rp = subprocess.run([sys.executable, pyp], capture_output=True, text=True, check=True)
        assert rp.stdout == exp, f"{flags}: {rp.stdout!r} != {exp!r}"
    # Verify -DN=1023 matches gcc
    subprocess.run(["gcc", "-O2", "-w", "-DN=1023", c_pp, "-o", os.path.join(td, "cli_pp_gcc")], check=True)
    assert subprocess.run([os.path.join(td, "cli_pp_gcc")], capture_output=True, text=True, check=True).stdout == "1023 0\n"
    # -I dir test + missing include error
    idir = os.path.join(td, "incdir")
    os.makedirs(idir)
    open(os.path.join(idir, "x.h"), "w").write("#define XVAL 99\n")
    inc_c = os.path.join(td, "use_x.c")
    open(inc_c, "w").write('#include "x.h"\nint main() { printf("%d\n", XVAL); return 0; }\n')
    r_miss = subprocess.run([sys.executable, STAGE1, inc_c], capture_output=True, text=True)
    assert r_miss.returncode == 1 and "use_x.c:1: error: cannot open include file 'x.h'" in r_miss.stderr, r_miss.stderr
    cp_inc = subprocess.run([sys.executable, STAGE1, "-I", idir, inc_c], capture_output=True, text=True, check=True)
    open(os.path.join(td, "use_x.py"), "w").write(cp_inc.stdout)
    assert subprocess.run([sys.executable, os.path.join(td, "use_x.py")], capture_output=True, text=True, check=True).stdout == "99\n"
    # Unknown option -Q
    r_unk = subprocess.run([sys.executable, STAGE1, "-Q", c_pp], capture_output=True, text=True)
    assert r_unk.returncode == 1 and "unknown option '-Q'" in r_unk.stderr, r_unk.stderr
    print("   CLI -D / -U / -I / unknown option ok")
