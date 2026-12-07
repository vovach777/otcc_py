#!/usr/bin/env python3
"""Build the sandbox check: otcc_check_<commit>.py + otcc_check_<commit>.data.txt

The .py is a small runner (a few KB: one sandbox timed out exec'ing a 1.2 MB
script); the .data.txt holds everything check_sandbox.py needs - compiler,
its C source, tests/, examples/, the checker and golden.json - as tar.xz in
base85 (~1.2 MB; the sandbox upload refused 1.68 MB). Put both files in the
sandbox and run the .py again and again until it prints ALL OK.

    python3 sandbox/check_sandbox.py --record     # refresh golden.json (needs gcc)
    python3 sandbox/make_bundle.py [outdir]
"""
import base64
import io
import lzma
import os
import subprocess
import sys
import tarfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILES = ["otcc_py.c", "otcc_py.py", "sandbox/check_sandbox.py", "sandbox/golden.json"]
DIRS = ["tests", "examples"]

STUB = '''#!/usr/bin/env python3
"""otcc_py full check for a Python-only sandbox (commit {commit}).

Needs otcc_check_{commit}.data.txt next to it (or in the working directory).
Run this file again and again until the last line says ALL OK (or FAILED).
Each call works about BUDGET_S seconds, saves progress in
otcc_check/_sbx_state.json and prints PAUSED; the next call continues.
  SECTIONS = None              all: 1..12, section 9 = 54 units (image x codec x encode/decode)
  SECTIONS = ["4", "9:9.3"]    only these (9:k image k, 9:k.c codec c, 9:k.c.e one step)
  BUDGET_S = 6                 seconds per call (None = everything in one call)
  RESET = True                 forget saved progress, start over
"""
import time
T0 = time.time()
SECTIONS = None
BUDGET_S = 6
RESET = False

import sys
sys.dont_write_bytecode = True
import base64, glob, io, os, shutil, tarfile

COMMIT = "{commit}"


def _data_file():
    here = os.path.dirname(os.path.abspath(globals().get("__file__", "x")))
    for d in (here, os.getcwd()):
        p = os.path.join(d, "otcc_check_" + COMMIT + ".data.txt")
        if os.path.exists(p):
            return p
    for p in glob.glob("*.txt") + glob.glob(os.path.join(here, "*.txt")):
        with open(p) as f:
            if f.readline().strip() == "OTCC_CHECK_DATA " + COMMIT:
                return p
    sys.exit("otcc_check_" + COMMIT + ".data.txt not found: put it next to this file")


def unpack(dest="otcc_check"):
    mark = os.path.join(dest, ".bundle_commit")
    if os.path.exists(mark) and open(mark).read() == COMMIT:
        return os.path.abspath(dest)          # already unpacked by an earlier call
    import lzma
    with open(_data_file()) as f:
        head = f.readline().strip()
        if head != "OTCC_CHECK_DATA " + COMMIT:
            sys.exit("data file is for another commit: " + head)
        data = lzma.decompress(base64.b85decode("".join(f.read().split())))
    if os.path.isdir(dest):
        shutil.rmtree(dest)
    with tarfile.open(fileobj=io.BytesIO(data)) as t:
        try:
            t.extractall(dest, filter="data")
        except TypeError:                     # Python < 3.12
            t.extractall(dest)
    with open(mark, "w") as f:
        f.write(COMMIT)
    return os.path.abspath(dest)


def run(sections=SECTIONS, budget=BUDGET_S, reset=RESET):
    root = unpack()
    sys.path.insert(0, os.path.join(root, "sandbox"))
    sys.modules.pop("check_sandbox", None)
    import check_sandbox
    print("otcc_py commit", COMMIT, "in", root)
    return check_sandbox.main(sections, budget=budget, reset=reset, t_start=T0)


run()
'''


def main():
    out_dir = sys.argv[1] if len(sys.argv) > 1 else ROOT
    commit = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT,
                            capture_output=True, text=True, check=True).stdout.strip()
    tracked = subprocess.run(["git", "ls-files"] + DIRS, cwd=ROOT, capture_output=True,
                             text=True, check=True).stdout.split()
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as t:
        for rel in FILES + tracked:
            ti = t.gettarinfo(os.path.join(ROOT, rel), rel)
            ti.uid = ti.gid = 0
            ti.uname = ti.gname = ""
            ti.mtime = 0
            ti.mode = 0o644
            with open(os.path.join(ROOT, rel), "rb") as f:
                t.addfile(ti, f)
    b85 = base64.b85encode(lzma.compress(buf.getvalue(), preset=9 | lzma.PRESET_EXTREME)).decode()
    base = os.path.join(out_dir, f"otcc_check_{commit}")
    with open(base + ".data.txt", "w") as f:
        f.write(f"OTCC_CHECK_DATA {commit}\n")
        for i in range(0, len(b85), 4000):
            f.write(b85[i:i + 4000] + "\n")
    with open(base + ".py", "w") as f:
        f.write(STUB.format(commit=commit))
    for ext in (".py", ".data.txt"):
        print(f"{base}{ext}: {os.path.getsize(base + ext)} bytes")
    print(f"{len(FILES) + len(tracked)} files packed")

if __name__ == "__main__":
    main()
