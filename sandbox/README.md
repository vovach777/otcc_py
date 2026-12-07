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

The bundle is two files: `otcc_check_<commit>.py` (a 2.6 KB runner: one
sandbox timed out exec'ing a 1.2 MB script) and `otcc_check_<commit>.data.txt`
(tar.xz in base85, ~1.2 MB: the upload refused 1.68 MB). Put both in the
sandbox and run the .py again and again until the last line is `ALL OK`
(or `FAILED: ...`). Settings at the top of the .py:

- `BUDGET_S = 6` - seconds per call. Unit times measured here are stored in
  `golden.json` (`--record` / `--times`); the check learns how much slower the
  sandbox is and does not start a unit that would not fit (one unit always
  runs, so it never stalls). Seen limits: ~7 s and ~20 s per call.
- `SECTIONS = ["4", "9:9.3"]` - only these: `9:k` image k of section 9,
  `9:k.c` codec c (1 palic89_typed, 2 palic89_codec, 3 pyr53), `9:k.c.e` /
  `9:k.c.d` its encode / decode step (the stream waits in `_sbx_cache.zip`).
- `RESET = True` - start over.

A unit that gets the call killed (container limit) is reported `TIMEOUT` on
the next call instead of being retried forever, so the run always ends with a
truthful ALL OK / FAILED. The longest unit is `9:9.3.e` (pyr53 `--trap`
encode of CLIC 1000x333): ~4.3 s here, ~7 s in the slowest sandbox seen.

Sandbox file limit (100): 52 files unpacked once, test images and the trap
builds / streams in single zip files, no `__pycache__`, scratch removed after
every unit (peak ~85).

Section 10 (gcc UBSan) can only replay what was recorded with gcc; in the
sandbox it checks that the recorded runs round-trip the same images.
