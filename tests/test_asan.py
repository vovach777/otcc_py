#!/usr/bin/env python3
"""Verify v5 ASan/LSan (UAF, alias UAF, double-free, interior-free, negative ptr, leaks with C lines)."""
import os, subprocess, sys

def compile_and_run(c_code, env=None, stdin=b""):
    py = subprocess.run([sys.executable, "otcc_py.py", "--asan"], input=c_code.encode(), capture_output=True, check=True).stdout
    open("_asan_tmp.py", "wb").write(py)
    r = subprocess.run([sys.executable, "_asan_tmp.py"], input=stdin, capture_output=True, env=env)
    os.remove("_asan_tmp.py")
    return r

# 1. Self-hosting fixpoint + 0 leaks in otcc_py itself
src = open("otcc_py.c", "rb").read()
st1 = open("otcc_py.py", "rb").read()
r_self = subprocess.run([sys.executable, "otcc_py.py"], input=src, capture_output=True, check=True)
assert r_self.stdout == st1, "Fixpoint mismatch!"
assert r_self.stderr == b"", f"Compiler leaked memory: {r_self.stderr}"
print("0. Self-hosting fixpoint + 0 compiler leaks OK")

# 2. UAF direct, via _cast alias, via _Ptr offset
for name, code in [
    ("UAF direct", "#include <stdlib.h>\nint main(){ int *p = malloc(16); p[0] = 42; free(p); return p[0]; }\n"),
    ("UAF alias", "#include <stdlib.h>\nint main(){ int *p = malloc(16); unsigned char *b = (unsigned char *)p; short *s = (short *)p; free(p); return b[0] + s[0]; }\n"),
    ("UAF _Ptr", "#include <stdlib.h>\nint main(){ int *p = malloc(16); int *q = p + 2; free(p); return q[0]; }\n"),
]:
    r = compile_and_run(code)
    assert r.returncode != 0 and b"released memoryview" in r.stderr, f"{name}: {r.stderr}"
    print(f"   {name} OK")

# 3. Double free (direct & alias) + interior free + negative _Ptr underflow
for name, code, needle in [
    ("Double free direct", "#include <stdlib.h>\nint main(){\nint *p = malloc(16);\nfree(p);\nfree(p);\nreturn 0;\n}\n", b"[ASan] double free detected at C line 5"),
    ("Double free alias", "#include <stdlib.h>\nint main(){\nint *p = malloc(16);\nunsigned char *b = (unsigned char *)p;\nfree(p);\nfree(b);\nreturn 0;\n}\n", b"[ASan] double free detected at C line 6"),
    ("Interior free", "#include <stdlib.h>\nint main(){\nint *p = malloc(16);\nfree(p + 1);\nreturn 0;\n}\n", b"[ASan] invalid free of interior pointer (offset 4) at C line 4"),
    ("Negative _Ptr", "#include <stdlib.h>\nint main(){ int *p = malloc(16); int *q = p + 1; return q[-2]; }\n", b"[ASan] negative out-of-bounds"),
]:
    r = compile_and_run(code)
    assert r.returncode != 0 and needle in r.stderr, f"{name}: {r.stderr}"
    print(f"   {name} OK")

# 4. Legal free(0) + LeakSanitizer + OTCC_LSAN=0
r = compile_and_run("#include <stdlib.h>\nint main(){ int *p = malloc(16); free(p); free(0); return 0; }\n")
assert r.returncode == 0 and r.stderr == b""
leak_c = "#include <stdlib.h>\nint main(){\nint *a = malloc(100);\nint *b = calloc(10, 4);\na[0] = b[0];\nreturn 0;\n}\n"
r = compile_and_run(leak_c)
assert r.returncode == 1 and b"[ASan/LSan] leaked 2 block(s), 140 byte(s): line 3 (100 B), line 4 (40 B)" in r.stderr
r_off = compile_and_run(leak_c, env=dict(os.environ, OTCC_LSAN="0"))
assert r_off.returncode == 0 and r_off.stderr == b""
print("   Legal free(0) + LeakSanitizer + OTCC_LSAN=0 OK")
print("ALL V5 ASAN/LSAN TESTS PASSED!")
