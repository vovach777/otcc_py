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

`otcc_check_<commit>.py` is one self-contained file: run it in the sandbox,
it unpacks into `./otcc_check/` and prints one line per section, then
`ALL OK` or `FAILED sections: ...`. `SECTIONS = ["4", "9"]` at the top runs
only those.

Section 10 (gcc UBSan) can only replay what was recorded with gcc; in the
sandbox it checks that the recorded runs round-trip the same images.
