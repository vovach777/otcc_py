#!/usr/bin/env python3
"""Build a single-file sandbox check: otcc_check_<commit>.py

The output embeds (tar.xz, base85: ~1.2 MB; zip+base64 was 1.68 MB and the
sandbox refused it as too large) everything check_sandbox.py needs: the
compiler, its C source, tests/, examples/, the checker and golden.json.
Run it in the sandbox as a normal Python file; it unpacks into
./otcc_check/ (working directory) and runs all sections.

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

Run this file as is, again and again, until the last line says ALL OK
(or FAILED: ...). Each call works for about BUDGET_S seconds, saves its
progress in otcc_check/_sbx_state.json and prints PAUSED; the next call
continues. Files: unpacked once into ./otcc_check/ (52 files), the check keeps
the working directory under ~85 files.
  SECTIONS = None            all: 1..12, section 9 = 27 units (9 images x 3 codecs)
  SECTIONS = ["4", "9:9"]    only these (9:k = image k of section 9)
  BUDGET_S = 30              seconds per call (None = everything in one call)
  RESET = True               forget saved progress, start over
"""
SECTIONS = None
BUDGET_S = 30
RESET = False

import sys
sys.dont_write_bytecode = True
import base64, io, os, shutil, tarfile
try:
    import lzma
except ImportError:
    sys.exit("this Python has no lzma module: ask for a zip build of the bundle")

COMMIT = "{commit}"
_DATA = (
{chunks}
)


def unpack(dest="otcc_check"):
    mark = os.path.join(dest, ".bundle_commit")
    if os.path.exists(mark) and open(mark).read() == COMMIT:
        return os.path.abspath(dest)          # already unpacked by an earlier call
    if os.path.isdir(dest):
        shutil.rmtree(dest)
    data = lzma.decompress(base64.b85decode("".join(_DATA)))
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
    return check_sandbox.main(sections, budget=budget, reset=reset)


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
    b64 = base64.b85encode(lzma.compress(buf.getvalue(), preset=9 | lzma.PRESET_EXTREME)).decode()
    chunks = "\n".join(f'    "{b64[i:i + 4000]}"' for i in range(0, len(b64), 4000))
    path = os.path.join(out_dir, f"otcc_check_{commit}.py")
    with open(path, "w") as f:
        f.write(STUB.format(commit=commit, chunks=chunks))
    print(f"{path}: {os.path.getsize(path)} bytes, {len(FILES) + len(tracked)} files")


if __name__ == "__main__":
    main()
