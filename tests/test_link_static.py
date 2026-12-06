#!/usr/bin/env python3
"""Verify v8.2 redefinition errors, static non-export, undefined references, and pyr53 amalgamation."""
import os, subprocess, sys, tempfile

ROOT = os.getcwd()
STAGE1 = os.path.join(ROOT, "otcc_py.py")

with tempfile.TemporaryDirectory() as td:
    # 1. Amalgamation a.c + b.c (both static h) -> compile error redefinition + note
    open(os.path.join(td, "a.c"), "w").write("static int h(int x) { return x + 1; }\nint fa(int x) { return h(x); }\n")
    open(os.path.join(td, "b.c"), "w").write("static int h(int x) { return x * 10; }\nint fb(int x) { return h(x); }\n")
    open(os.path.join(td, "amalg_bad.c"), "w").write('#include "a.c"\n#include "b.c"\nint main() { printf("%d %d\\n", fa(1), fb(1)); return 0; }\n')
    r = subprocess.run([sys.executable, STAGE1, os.path.join(td, "amalg_bad.c")], capture_output=True, text=True)
    assert r.returncode == 1, f"expected rc=1, got {r.returncode}"
    assert "b.c:1: error: redefinition of 'h'" in r.stderr, r.stderr
    assert "a.c:1: note: previous definition is here" in r.stderr, r.stderr
    print("   amalgamation redefinition error + note ok")

    # 2. Amalgamation with distinct static names == gcc
    open(os.path.join(td, "b2.c"), "w").write("static int h2(int x) { return x * 10; }\nint fb(int x) { return h2(x); }\n")
    open(os.path.join(td, "amalg_ok.c"), "w").write('#include "a.c"\n#include "b2.c"\nint main() { printf("%d %d\\n", fa(1), fb(1)); return 0; }\n')
    cp = subprocess.run([sys.executable, STAGE1, os.path.join(td, "amalg_ok.c")], capture_output=True, text=True, check=True)
    open(os.path.join(td, "amalg_ok.py"), "w").write(cp.stdout)
    rp = subprocess.run([sys.executable, os.path.join(td, "amalg_ok.py")], capture_output=True, text=True, check=True)
    assert rp.stdout == "2 10\n", rp.stdout
    print("   amalgamation distinct static names ok")

    # 3. Prototype + definition of same function in one file -> ok
    open(os.path.join(td, "proto_ok.c"), "w").write("int f(int x);\nint f(int x) { return x + 5; }\nint main() { printf(\"%d\\n\", f(3)); return 0; }\n")
    cp = subprocess.run([sys.executable, STAGE1, os.path.join(td, "proto_ok.c")], capture_output=True, text=True, check=True)
    open(os.path.join(td, "proto_ok.py"), "w").write(cp.stdout)
    rp = subprocess.run([sys.executable, os.path.join(td, "proto_ok.py")], capture_output=True, text=True, check=True)
    assert rp.stdout == "8\n", rp.stdout
    print("   prototype + definition in same file ok")

    # 4. Modular a, b with static h, main via headers -> 2 10 == gcc
    open(os.path.join(td, "a.h"), "w").write("int fa(int x);\n")
    open(os.path.join(td, "b.h"), "w").write("int fb(int x);\n")
    open(os.path.join(td, "m_ok.c"), "w").write('#include "a.h"\n#include "b.h"\nint main() { printf("%d %d\\n", fa(1), fb(1)); return 0; }\n')
    open(os.path.join(td, "otcc_rt.py"), "wb").write(subprocess.run([sys.executable, STAGE1, "--emit-rt"], cwd=td, capture_output=True, check=True).stdout)
    open(os.path.join(td, "a.py"), "wb").write(subprocess.run([sys.executable, STAGE1, "--mod", "a", "a.c"], cwd=td, capture_output=True, check=True).stdout)
    open(os.path.join(td, "b.py"), "wb").write(subprocess.run([sys.executable, STAGE1, "--mod", "b", "b.c"], cwd=td, capture_output=True, check=True).stdout)
    open(os.path.join(td, "m_ok.py"), "wb").write(subprocess.run([sys.executable, STAGE1, "--use-rt", "m_ok.c"], cwd=td, capture_output=True, check=True).stdout)
    rp = subprocess.run([sys.executable, "m_ok.py"], cwd=td, capture_output=True, text=True, check=True)
    assert rp.stdout == "2 10\n", rp.stdout
    print("   modular static isolation (2 10) ok")

    # 5. Modular: main calls declared-but-undefined h() -> compile error with file:line before main
    open(os.path.join(td, "m_undef.c"), "w").write('int h(int x);\nint main() {\n    return h(1);\n}\n')
    r = subprocess.run([sys.executable, STAGE1, "--use-rt", "m_undef.c"], cwd=td, capture_output=True, text=True)
    assert r.returncode == 1 and "m_undef.c:3: error: undefined reference to 'h'" in r.stderr, r.stderr
    print("   modular undefined reference (compile error) ok")

    # 6. Modular: h declared in a.h, but static in a.c -> link error before main with file:line
    open(os.path.join(td, "a_bad.h"), "w").write("int fa(int x);\nint h(int x);\n")
    open(os.path.join(td, "a_bad.c"), "w").write("static int h(int x) { return x + 1; }\nint fa(int x) { return h(x); }\n")
    open(os.path.join(td, "m_stat.c"), "w").write('#include "a_bad.h"\nint main() { printf("%d\\n", h(41)); return 0; }\n')
    open(os.path.join(td, "a_bad.py"), "wb").write(subprocess.run([sys.executable, STAGE1, "--mod", "a_bad", "a_bad.c"], cwd=td, capture_output=True, check=True).stdout)
    open(os.path.join(td, "m_stat.py"), "wb").write(subprocess.run([sys.executable, STAGE1, "--use-rt", "m_stat.c"], cwd=td, capture_output=True, check=True).stdout)
    r = subprocess.run([sys.executable, "m_stat.py"], cwd=td, capture_output=True, text=True)
    assert r.returncode == 1 and "a_bad.h:2: link error: undefined reference to 'h'" in r.stderr, r.stderr
    print("   modular static non-export link error ok")

    # 7. Amalgamation of pyr53 (#include 3 .c files) -> stream == gcc
    am = os.path.join(td, "pyr_amalg")
    os.makedirs(am)
    for fn in os.listdir(os.path.join(ROOT, "examples", "pyr53")):
        open(os.path.join(am, fn), "wb").write(open(os.path.join(ROOT, "examples", "pyr53", fn), "rb").read())
    open(os.path.join(am, "all.c"), "w").write('#include "fse4_mini.c"\n#include "xf16_scalar.c"\n#include "pyr53_scalar.c"\n')
    open(os.path.join(am, "all.py"), "wb").write(subprocess.run([sys.executable, STAGE1, "all.c"], cwd=am, capture_output=True, check=True).stdout)
    subprocess.run(["gcc", "-O2", "fse4_mini.c", "xf16_scalar.c", "pyr53_scalar.c", "-o", "p53_gcc"], cwd=am, check=True)
    crop = open(os.path.join(ROOT, "tests", "data", "photo128.ppm"), "rb").read()
    rg = subprocess.run([os.path.join(am, "p53_gcc")], input=crop, capture_output=True, check=True).stdout
    rp = subprocess.run([sys.executable, "all.py"], cwd=am, input=crop, capture_output=True, check=True)
    assert rp.stdout == rg and rp.stderr == b"", f"amalg pyr53 mismatch or stderr={rp.stderr}"
    print("   pyr53 amalgamation == gcc ok")
