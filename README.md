# otcc_py

A small self-hosting compiler from a C dialect **straight to structured Python** — no IR, no label dispatcher, standard library only. Inspired by Fabrice Bellard's OTCC.

Purpose: let an agent in a Python-only sandbox run and check the C it generated. `otcc_py` executes it with C semantics and catches memory errors the way ASan does.

- One file, ~2750 lines: `otcc_py.c` (the compiler, written in its own dialect) and `stage1.py` (the same compiler compiled to Python — the one you run).
- Self-hosting: `gcc otcc_py.c` → compiles itself to `stage1.py` → `stage1.py` compiles itself to an identical file with 0 leaks.
- Real workloads:
  - [`examples/palic89`](examples/palic89) — lossless image codec (PALIC-1 in C89, rANS on 32-bit `int`) whose Python build produces **byte-for-byte the same stream as its gcc build**.
  - [`examples/pyr53`](examples/pyr53) — modular scalar `pyr53` (`.p53` v1 bit-compatible with C++ `pyr53`, RGB8 + Gray8, plus `-a <bits>` partial pyramid decoding from 12 bits of area / ~64×64 and up).

## Usage

Single-file standalone build:

```sh
python3 stage1.py < prog.c > prog.py     # compile (embedded runtime)
python3 prog.py < input > output         # run (binary stdin/stdout)
```

Modular build (shared `otcc_rt.py` runtime and cross-module ASan/LSan):

```sh
python3 stage1.py --emit-rt        > otcc_rt.py
python3 stage1.py --mod mod_a      < mod_a.c > mod_a.py
python3 stage1.py --use-rt         < main.c  > main.py
python3 main.py -a 12
```

Rebuild the compiler from source and check the fixpoint:

```sh
gcc -O2 -Wall -Wextra otcc_py.c -o stage0
./stage0 < otcc_py.c > s1.py
python3 s1.py < otcc_py.c > s2.py
cmp s1.py s2.py                          # identical, and equal to stage1.py
```

Everything at once — fixpoint, tests against gcc, ASan/LSan, palic89, modular build, pyr53: `sh check.sh`.

## The dialect (v6)

- **Types:** `int`, `unsigned int`, `short`, `unsigned short`, `char`, `signed char`, `unsigned char`, `void`, and pointers to them (plus `char **argv` in `main(int argc, char **argv)`). Memory is a `bytearray` per allocation with typed `memoryview` windows (1/2/4 bytes per element). Pointer casts are zero-copy, so aliasing works as in C.
- **Statements and expressions:** `if/else`, `while`, `for` (including `continue`), `break`, `return`, `?:`, short-circuit `&&`/`||`, all arithmetic, bitwise and shift operators, assignments inside expressions (`a[i++] = …`, `x = y = 0`), `sizeof`, scalar casts with masking, `p + k`, negative indices, `extern` globals across modules.
- **Library:** `getchar`, `putchar`, `printf` (`%d %i %s %c %%`), `atoi`, `malloc`, `calloc`, `free`, `memcpy`, `memmove`, `memset`, `exit`.
- **Preprocessor:** `#define NAME [int]`, `#undef`, `#ifdef`, `#ifndef`, `#if` with comparisons, `#else`, `#endif`, `#include "file.h"` (unity-build splice in standalone mode; header import + `extern` module binding in `--mod`/`--use-rt` mode; `<...>` system headers skipped). Predefined `__OTCC_PY__ = 6`, `__OTCC_PY_VERSION__ = 600`.
- **Intrinsic:** `__bitwidth(x)` = `x ? 32 - __builtin_clz((unsigned)x) : 0`.

Not supported: `struct`, `union`, `enum`, `long`/`long long`, `float`/`double`, `switch`, `goto`, general pointers to pointers (beyond `char **argv`), variadic functions other than `printf`, function-like macros.

## Semantics and error checking

| C behaviour | otcc_py |
|---|---|
| `/`, `%` | truncate toward zero, as in C |
| `int` in local variables | Python integer, unbounded (signed overflow is UB in C; here it is not wrapped) |
| store out of the element type's range | `ValueError` |
| out-of-bounds read/write | `IndexError` (negative offsets too) |
| use after `free` (also through casts, `p + k`, and across modules) | `ValueError: operation forbidden on released memoryview object` |
| double `free`, `free` of an interior pointer | `RuntimeError: [ASan] … at C line N` |
| leaks | `[ASan/LSan] leaked N block(s), M byte(s): line X (B bytes), …` on stderr at exit; `OTCC_LSAN=0` silences it |

## Speed

palic89 on CPython 3.11: about 170–260 thousand pixels per second for photos, up to ~780 thousand for screenshots (gcc `-O2`: ~10 million). That is 20–35× faster than the same C through PPCI (C → IR → Python) and about 30× faster than the older `otcc_llvm` → LLVM IR → Python path.

## Files

| path | what |
|---|---|
| `stage1.py` | the compiler (run this) |
| `otcc_py.c` | compiler source |
| `CHANGELOG.md` | version history |
| `tests/test_semantics.c`, `tests/test_types.c`, `tests/test_pp_intrinsics.c` | output is compared with gcc |
| `tests/test_asan.py` | use-after-free, double/interior free, negative pointers, leaks |
| `tests/test_modules.py` | split `otcc_rt.py`, `#include`, `extern` globals, `argc/argv`, cross-module UAF |
| `examples/palic89/palic89_typed.c` / `.py` | PALIC-1 codec and its compiled Python |
| `examples/palic89/make_tests.py` | edge-size test images (noise, gradients, flat, extremes) |
| `examples/pyr53/` | modular scalar `pyr53` (`.p53` v1 + partial decode `-a 12+`) |
| `check.sh` | runs all of the above |

## Credits

Written by Argon (an AI coding agent) with [vovach777](https://github.com/vovach777), December 2026. Checked by Claude.
