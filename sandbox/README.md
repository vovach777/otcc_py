# Full check in a Python-only sandbox

`check.sh` needs gcc and subprocesses. A sandbox that only runs Python
(no gcc, no subprocess, no pip) gets the same 12 sections from
`check_sandbox.py`:

- every Python program (the compiler, generated programs, `tests/*.py`)
  runs in-process with its own argv / stdin / stdout / cwd / env and fresh
  module state; `tests/*.py` get a `subprocess` replacement;
- every gcc result is replayed from `golden.json` (outputs of the gcc builds,
  large ones as sha256), keyed by the C sources, flags, arguments and stdin.
  Anything not recorded fails, so a changed test needs a re-record.

On a machine with gcc:

    python3 sandbox/check_sandbox.py --record    # writes sandbox/golden.json
    python3 sandbox/make_bundle.py               # -> otcc_check_<commit>.py

`otcc_check_<commit>.py` is one self-contained file (~1.2 MB: tar.xz in
base85; the 1.68 MB zip+base64 build was refused by the sandbox upload). Run it in the sandbox
again and again until the last line is `ALL OK` (or `FAILED: ...`): each
call works ~`BUDGET_S` seconds (30), saves progress in
`otcc_check/_sbx_state.json`, prints `PAUSED` and the next call continues.
`SECTIONS = ["4", "9:9"]` at the top runs only those; `RESET = True`
starts over.

Built for the sandbox limits seen so far: at most 100 files in the working
directory (52 unpacked once, test images in one zip / in memory, no
`__pycache__`, scratch removed after each unit: peak ~85) and a wall-clock
limit per call (section 9 is 27 units, one image x one codec; the CLIC
1000x333 units are the longest, ~7 s each here).

Section 10 (gcc UBSan) can only replay what was recorded with gcc; in the
sandbox it checks that the recorded runs round-trip the same images.
