# otcc_py

A small self-hosting compiler from a C dialect **straight to structured Python** — no IR, no label dispatcher, standard library only. Inspired by Fabrice Bellard's OTCC.

Purpose: let an agent in a Python-only sandbox run and check the C it generated. `otcc_py` executes it with C semantics and catches memory, type, overflow, and syntax errors with C file:line diagnostics.

- One file, ~4400 lines: `otcc_py.c` (the compiler, written in its own dialect) and `otcc_py.py` (the same compiler compiled to Python — the one you run).
- Self-hosting: `gcc otcc_py.c` → compiles itself to `otcc_py.py` → `otcc_py.py` compiles itself to an identical file with 0 leaks.
- Real workloads:
  - [`examples/palic89`](examples/palic89) — lossless image codec (PALIC-1 in C89, rANS on 32-bit `int`), both the typed version (`palic89_typed.c`) and codec-Argon's unmodified `palic89_codec.c`, whose Python builds produce **byte-for-byte the same stream as their gcc builds**.
  - [`examples/pyr53`](examples/pyr53) — modular scalar `pyr53` (`.p53` v1 bit-compatible with C++ `pyr53`, RGB8 + Gray8, plus `-a <bits>` partial pyramid decoding from 12 bits of area / ~64×64 and up).

## Usage

Single-file standalone build:

```sh
python3 otcc_py.py < prog.c > prog.py                  # compile from stdin
python3 otcc_py.py --src prog.c < prog.c > prog.py     # attach C filename for diagnostics
python3 otcc_py.py --trap --src prog.c < prog.c > prog.py  # trap signed int32 & shift UB (-ftrapv)
python3 otcc_py.py -DN=1023 -I incdir --pedantic --Werror prog.c > prog.py  # -D/-U/-I, --pedantic, --Werror
python3 otcc_py.py --strip prog.c > prog.py            # omit _LMAP for cleaner standalone output
python3 otcc_py.py --no-asan prog.c > prog.py          # disable ASan/LSan memory checks (faster)
python3 otcc_py.py --indent=2 prog.c > prog.py         # custom indentation width (default 4, min 1)
python3 otcc_py.py --compact prog.c > prog.py          # minimal release build (strip + no-asan + tree-shake + indent=1)
python3 tools/pack_py.py prog.py -o prog_packed.py     # lzma+base85 self-extracting .py (works on modules too)
python3 otcc_py.py --line-buffered prog.c > prog.py    # stdout flushed at each newline (animations, endless main)
python3 otcc_py.py prog.c > prog.py                    # compile directly from file
python3 prog.py < input > output                      # run (binary stdin/stdout)
```

Modular build (shared `otcc_rt.py` runtime and cross-module ASan/LSan + per-module `_LMAP`):

```sh
python3 otcc_py.py --emit-rt        > otcc_rt.py
python3 otcc_py.py --mod mod_a      < mod_a.c > mod_a.py
python3 otcc_py.py --use-rt         < main.c  > main.py
python3 main.py -a 12
```

Rebuild the compiler from source and check the fixpoint:

```sh
gcc -O2 -Wall -Wextra otcc_py.c -o stage0
./stage0 < otcc_py.c > s1.py
python3 s1.py < otcc_py.c > s2.py
cmp s1.py s2.py                          # identical, and equal to otcc_py.py
```

Everything at once — fixpoint, tests against gcc, ASan/LSan, palic89 (typed + unmodified), modular build, pyr53 (`-a 12/-a 14`), diagnostics, `--trap`: `sh check.sh`.

## The dialect (v8.9)

- **Data model (LLP64, signed `char`):** `char` = 1 (signed `int8`, `-128..127`, matching x86-64 `gcc` across locals, `char *`, string literals, and `argv`), `short` = 2, `int` = 4, `long` = 4, pointer (`T *`) = 8. `long long` is rejected with a compile error. `argv` and file paths use `os.fsencode()` / raw bytes (UTF-8, Cyrillic, and non-UTF-8 byte filenames work as in C).
- **Types & `unsigned` rule:** `int`, `long`, `short`, `char`, `signed char`, `void`, and pointers/arrays of them (including `unsigned char *`, `unsigned short *`, `unsigned int *`, and fixed-size local/global arrays `T a[N]`). **Scalar `unsigned` variables/parameters are rejected at compile time** (`unsigned` is memory-only plus explicit casts `(unsigned int)x`, `(unsigned short)x`, `(unsigned char)x` and `u`/`U` integer literals).
- **32-bit unsigned expressions (`u32`):** values from `(unsigned int)x`, `*p`/`p[i]` on `unsigned int *`, and `u`/`U` literals propagate `u32` semantics: `+`, `-`, `*`, `<<`, `~`, unary `-` wrap mod $2^{32}$; `>>`, `&`, `|`, `^`, `/`, `%` preserve `u32`; assigning `u32` to `int` narrows via `_i32()`; **mixed signed/unsigned comparisons (`-1 < 1u`) are rejected at compile time**.
- **Statements and expressions:** `if/else`, `while`, `for` (including `continue`), `break`, `return`, `?:`, short-circuit `&&`/`||`, all arithmetic/bitwise/shift operators (including `<<=`/`>>=`), `*p = rhs`, `&local` and `&a[i]` (via escape analysis — non-escaped locals remain plain Python variables), C89 `sizeof(type)` and `sizeof unary-expression` (with or without parentheses), `static`, `const`, `extern` globals across modules.
- **Library:** `getchar`, `putchar`, `printf`, `fprintf(stderr, ...)` (`%d %i %u %x %s %c %%`), `EOF`, `atoi`, `malloc`, `calloc`, `free`, `memcpy`, `memmove`, `memset`, `exit`.
- **Preprocessor:** `#define NAME` (flag = `1`), `#define NAME atom` (int/char literal, defined macro, unary `- + ~ !`), `#define NAME (const_expr)` (parenthesized C89 constant expression: unary `- + ~ !`, `* / % + - << >> < <= > >= == != & ^ | && || ?:`, char literals, dec/hex/oct with `u`/`l` suffixes; unparenthesized operator expressions, undefined macros in `#define`, and function-like macros are compile errors), `#undef`, `#ifdef`, `#ifndef`, `#if` (full constant expressions + `defined(X)`/`defined X`), `#else`, `#endif`, `#include "file.h"`, CLI `-DNAME[=EXPR]`. Predefined `__OTCC_PY__ = 8`, `__OTCC_PY_VERSION__ = 890`, `EOF = -1`.
- **Intrinsic:** `__bitwidth(x)` = `x ? 32 - __builtin_clz((unsigned)x) : 0`.

Not supported: `struct`, `union`, `enum`, `long long`, `float`/`double`, `switch`, `goto`, general pointers to pointers (beyond `char **argv`), variadic functions other than `printf`/`fprintf`, function-like macros.

## Semantics and error checking

| C behaviour | otcc_py v8 |
|---|---|
| syntax / dialect / link error (`unsigned` scalar, `long long`, mixed compare, redefinition, undefined reference, `static` non-export) | `file.c:line: error: ...` on stderr, exit code 1 |
| unsequenced variable mod/access (`a[i] = i++`, `i = i++ + 1`) | `file.c:line: warning: unsequenced modification and access` on stderr by default (`--Werror` turns into error) |
| same function called twice in one expression (`in_u8() | (in_u8() << 8)`) | under `--pedantic` only (`file.c:line: warning: ... called twice`; `--pedantic --Werror` turns into error) |
| `/`, `%` | truncate toward zero, as in C; division by zero → C runtime error on stderr, exit 1 |
| `int` in local variables | Python integer, unbounded by default; with `--trap`, signed `+`, `-`, `*`, `/`, unary `-`, `++`, `--`, `+=`, `-=`, `*=`, `/=` check `[-2^31, 2^31-1]` (`signed integer overflow`), and signed `<<`, `>>`, `<<=`, `>>=` also check `x < 0` on left shift (`left shift of negative value`) and shift exponent `< 0` or `>= 32` (`shift exponent out of range`), exit 1 |
| store out of element type's range (incl. unsigned memory) | trap: `file.c:line: in func(): runtime error: value out of range for typed memory`, exit 1 (use explicit `(unsigned ...)(...)` for intentional wrap) |
| out-of-bounds read/write (past end of buffer) | always caught (`memoryview` `IndexError`), even with `--no-asan` |
| negative index on bare pointer/array (`p[-1]`, `a[i]` with `i < 0`) or `_Ptr` | caught by default (`[ASan] negative out-of-bounds ...`, exit 1); disabled by `--no-asan` (valid interior `p = buf + 4; p[-1]` still works) |
| use after `free` or stack-use-after-return (`&a[0]` of local array) | caught by default (`use-after-free`, exit 1); disabled by `--no-asan` |
| double `free`, `free` of an interior pointer | caught by default (`[ASan] ... at C line N`, exit 1); disabled by `--no-asan` |
| leaks | caught by default (`[ASan/LSan] leaked ...` on stderr; `OTCC_LSAN=0` silences it); disabled by `--no-asan` |

## Speed

palic89 on CPython 3.11: about 170–260 thousand pixels per second for photos, up to ~780 thousand for screenshots (gcc `-O2`: ~10 million). With `--trap` enabled (debug sanitizer mode), `palic89_typed` runs ~1.9–2.0× slower; without `--trap`, overhead is 0%.

## Files

| path | what |
|---|---|
| `otcc_py.py` | the compiler (run this) |
| `otcc_py.c` | compiler source |
| `CHANGELOG.md` | version history |
| `tests/test_semantics.c`, `tests/test_types.c`, `tests/test_pp_intrinsics.c` | output is compared with gcc |
| `tests/test_asan.py` | use-after-free, double/interior free, negative pointers, leaks |
| `tests/test_modules.py` | split `otcc_rt.py`, `#include`, `extern` globals, `argc/argv`, cross-module UAF |
| `tests/test_diag.py`, `tests/diag/`, `tests/data/` | v7/v8.1 dialect, `sizeof` unary, `--trap`, real PPM crops, and diagnostics suite |
| `tests/test_expr_fuzz.py`, `tests/test_v85_codegen.py` | 3050-expression precedence fuzzer vs gcc UBSan, scoped `global`, ASCII `printf`, safe `for`/`range`, `--strip` |
| `examples/palic89/palic89_typed.c` / `.py` | PALIC-1 typed codec and its compiled Python |
| `examples/palic89/palic89_codec.c` | codec-Argon's unmodified PALIC-1 C89 codec |
| `examples/palic89/make_tests.py` | edge-size test images (noise, gradients, flat, extremes) |
| `examples/pyr53/` | modular scalar `pyr53` (`.p53` v1 + partial decode `-a 12/-a 14`) |
| `tools/pack_py.py` | standalone/modular `lzma`+`base85` self-extracting packer |
| `check.sh` | runs all of the above |

## Credits

Written by Argon (an AI coding agent) with [vovach777](https://github.com/vovach777), December 2026. Checked by Claude.
