# Changelog

## v6 — 2026-12-06
- Added split-runtime modular compilation (`--emit-rt` -> `otcc_rt.py`, `--mod <name>`, `--use-rt`), sharing a single `_LIVE` ASan/LSan registry across compiled Python modules.
- Added `#include "file.h"` preprocessor support: unity-build splice in standalone mode, header prototype & `extern` import generation in modular mode.
- Added `extern` global variable support across modules without C code edits (rewritten to `mod.var` in importing modules).
- Added `main(int argc, char **argv)` CLI argument support (`_ARGV`), `atoi()`, and lazy binary stdin loading in `_getchar()`.
- Bumped predefined dialect macros to `__OTCC_PY__ = 6` and `__OTCC_PY_VERSION__ = 600`.
- Added `tests/test_modules.py` and `examples/pyr53/` (modular scalar `.p53` v1 codec with partial pyramid decoding `-a <bits>` from 12 bits of area and above), wired into `check.sh`.

## v5 — 2026-12-06
- Added built-in ASan/LSan runtime (`memoryview.release()` across all `_cast` aliases, double-free and interior-pointer free detection with C line numbers, negative `_Ptr` underflow check, and leak summary on stderr).
- Initial GitHub publication (`088505b`).
