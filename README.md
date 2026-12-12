# otcc_py

A small self-hosting compiler from a C dialect **straight to structured Python** — no IR, no label dispatcher, standard library only. Inspired by Fabrice Bellard's OTCC.

Purpose: let an agent in a Python-only sandbox run and check the C it generated. `otcc_py` executes it with C semantics and catches memory, type, overflow, and syntax errors with C file:line diagnostics.

- One file, ~4400 lines: `otcc_py.c` (the compiler, written in its own dialect) and `otcc_py.py` (the same compiler compiled to Python — the one you run).
- Self-hosting: `gcc otcc_py.c` → compiles itself to `otcc_py.py` → `otcc_py.py` compiles itself to an identical file with 0 leaks.
- Real workloads:
  - [`examples/palic89`](examples/palic89) — lossless image codec (PALIC-1 in C89, rANS on 32-bit `int`), both the typed version (`palic89_typed.c`) and codec-Argon's unmodified `palic89_codec.c`, whose Python builds produce **byte-for-byte the same stream as their gcc builds**.
  - [`examples/palic23`](examples/palic23) — the same codec on the C23 subset: zigzag `zz9`/`zz8` as single-return `static inline` functions on `unsigned _BitInt(9)`/`(8)` (no branches, no store masks); stream identical to palic89 (reference compiler: clang ≥ 16 `-std=c23`).
  - [`examples/pyr53`](examples/pyr53) — modular scalar `pyr53` (`.p53` v1 bit-compatible with C++ `pyr53`, RGB8 + Gray8, plus `-a <bits>` partial pyramid decoding from 12 bits of area / ~64×64 and up).

## Usage

Single-file standalone build:

```sh
python3 otcc_py.py < prog.c > prog.py                  # compile from stdin
python3 otcc_py.py --src prog.c < prog.c > prog.py     # attach C filename for diagnostics
python3 otcc_py.py --trap --src prog.c < prog.c > prog.py  # trap signed int32 & shift UB (-ftrapv)
python3 otcc_py.py -DN=1023 -I incdir --pedantic --Werror prog.c > prog.py  # -D/-U/-I, --pedantic, --Werror
python3 otcc_py.py --strip prog.c > prog.py            # omit _LMAP for cleaner standalone output
python3 otcc_py.py --asan prog.c > prog.py             # enable ASan/LSan memory checks (alias: -fsanitize=address)
python3 otcc_py.py --heap=256 --stack=8 --mem-reserve=32 prog.c > prog.py  # explicit heap/stack limits & OOM reserve (MiB)
python3 otcc_py.py --no-asan prog.c > prog.py          # silent compatibility alias (fast mode is the default)
python3 otcc_py.py --no-inline prog.c > prog.py        # emit runtime helper calls & keep inline functions as calls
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

## CLI Options

Syntax: `python3 otcc_py.py [options] file.c [-o out.py] [-- program args]` (or stdin / `-`).
Fast mode (no memory sanitizer, `-O0`) is the default. Unknown options print an error with `--help` hint and exit with code `2`.

| Option | Description | Aliases |
|---|---|---|
| `file.c` / `-` | Input C source file; `-` or no file reads from `stdin` | — |
| `-o FILE` | Write generated Python to `FILE` (default: `stdout`) | `-oFILE` |
| `--run` | Compile and run immediately (program args after `--`) | — |
| `-E` | Preprocess only (not supported in single-pass `otcc_py`; exits with error) | — |
| `--src NAME` | Filename for diagnostics when reading `stdin` | — |
| `-fsanitize=address` | Enable ASan/LSan memory checks (default: OFF) | `--asan` |
| `--no-asan` | Disable memory checks (default, compatibility) | — |
| `-ftrapv` | Trap signed integer overflow and invalid shifts | `--trap` |
| `-O0`, `-O1`, `-O2` | Accepted for CLI compatibility (`otcc_py` is single-pass) | `-O` |
| `--no-inline` | Disable `static inline` expansion and emit runtime helper calls | — |
| `--float-eval=float\|double` | Floating-point evaluation precision (default: `float`) | — |
| `-mlong=64` | Size of C `long` in bits (`64` accepted; `32` exits with error) | — |
| `--heap=MiB`, `--stack=MiB`, `--mem-reserve=MiB` | Heap/stack limits and `/proc/meminfo` OOM reserve (MiB) | — |
| `-D NAME[=V]`, `-U NAME`, `-I DIR` | Preprocessor macro/include controls (attached or separated) | — |
| `-Wall`, `--pedantic`, `-Werror` | Diagnostics & warnings-as-errors | `--Werror` |
| `--standalone` | Standalone `.py` with embedded runtime (default) | — |
| `--strip` | Omit `_LMAP` source map for cleaner standalone output | — |
| `--indent=N` | Indentation width in spaces (default `4`, min `1`) | — |
| `--compact` | Minimal release build (`--strip --no-asan --indent=1` + tree-shake) | — |
| `--line-buffered` | Flush `stdout` at each newline | — |
| `-c` | Compile as importable module without `main()` (module name from file or `--mod`) | `--mod NAME` |
| `--emit-rt` | Emit shared `otcc_rt.py` runtime for modular builds | — |
| `--use-rt` | Import shared `otcc_rt.py` instead of embedding runtime | — |
| `-h` | Show help and exit | `--help` |
| `--version` | Show version and ABI triplet (`any-cpython-any-f64`) | — |

Everything at once — fixpoint, tests against gcc, ASan/LSan, palic89 (typed + unmodified), modular build, pyr53 (`-a 12/-a 14`), diagnostics, `--trap`: `sh check.sh`.

## The dialect (v8.26)

- **Data model (LP64, ABI `any-cpython-any-f64`, signed `char`):** `char` = 1 (signed `int8`, `-128..127`, matching x86-64 `gcc` across locals, `char *`, string literals, and `argv`), `short` = 2, `int` = 4, `long` = 8, `long long` = 8 (same 64-bit type as `int64_t` / `uint64_t`), `float` = 4 (stdlib `struct` IEEE binary32, or Python `float` under `--float-eval=double`), `double` = 8 (Python `float`), pointer (`T *`) / `size_t` / `ptrdiff_t` / `intptr_t` / `intmax_t` = 8. `argv` and file paths use `os.fsencode()` / raw bytes (UTF-8, Cyrillic, and non-UTF-8 byte filenames work as in C).
- **Types & `unsigned` rule:** `int`, `long`, `short`, `char`, `signed char`, `void`, and pointers/arrays of them (including `unsigned char *`, `unsigned short *`, `unsigned int *`, and fixed-size local/global/static 1D & multidimensional arrays `T a[N]`, `T a[M][N]`, pointer-to-array `T (*p)[N]`, array parameters `T a[][N]`, and pointer arrays `T *a[N]`). Standard `unsigned` scalars (`unsigned`, `unsigned int`, `unsigned char`, `unsigned short`, `unsigned long`) are supported everywhere (with `unsigned char`/`short` promoting to `int`); `#include <stdint.h>` and `#include <inttypes.h>` provide exact, `least`, `intmax_t`/`uintmax_t`, CPython-tuned `fast` types (`_BitInt(31/30/61/60)`), limit macros, `INTn_C`/`UINTn_C`, and `PRI*` format macros.
- **32-bit unsigned expressions (`u32`):** values from `(unsigned int)x`, `*p`/`p[i]` on `unsigned int *`, and `u`/`U` literals propagate `u32` semantics: `+`, `-`, `*`, `<<`, `~`, unary `-` wrap mod $2^{32}$; `>>`, `&`, `|`, `^`, `/`, `%` preserve `u32`; assigning `u32` to `int` narrows via `_i32()`; **mixed signed/unsigned comparisons (`-1 < 1u`) are rejected at compile time**.
- **Statements and expressions:** `if/else`, `while`, `do ... while`, `for` (including `continue`), `switch`/`case`/`default`, `break`, `return`, comma operator, reverse indexing (`i[a]`), `?:`, short-circuit `&&`/`||`, all arithmetic/bitwise/shift operators (including `<<=`/`>>=`/`&=`/`|=`/`^=` and memory `a[i] += v`, `++a[i]`, `(*p)++`, `*p += v`), `*p = rhs`, `&local` and `&a[i]` (via escape analysis — non-escaped locals remain plain Python variables), C89 `sizeof(type)` and `sizeof unary-expression` (with or without parentheses), `static`, `const`, `inline` / `static inline` (single-return functions expanded hygienically at call sites unless `--no-inline`), `extern` globals across modules.
- **Library:** `getchar`, `putchar`, `puts`, `printf`, `fprintf(stderr, ...)`, `scanf` (`%d %i %u %x %X %o %f %F %e %E %g %G %a %A %s %c %%`, flags/width/precision/`*`), `EOF`, `atoi`, `malloc`, `calloc`, `free`, `memcpy`, `memmove`, `memset`, `exit`, plus `math.h` (`sqrt`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `sinh`, `cosh`, `tanh`, `exp`, `log`, `log10`, `pow`, `floor`, `ceil`, `fabs`, `fmod`, `isnan`, `isinf`).
- **Preprocessor:** Bellard/OTCC-style on-the-fly object-like text macros (`#define NAME body`, CLI `-DNAME[=body]`, arbitrary token text including `0xFFFFFFFFu`, `putchar`, `"str"`, `2+3`, nested macros, C89 self-recursion guard without infinite loops; function-like `#define F(x)` is a compile error), `#undef`, `#ifdef`, `#ifndef`, `#if`/`#elif` (macro-expanded + full C89 constant-expression evaluator with `defined(X)`/`defined X` and 32-bit unsigned literals), `#else`, `#endif`, `#include "file.h"`. Predefined `__OTCC_PY__ = 8`, `__OTCC_PY_VERSION__ = 907`, `BITINT_MAXWIDTH = 64`, `EOF = -1`.
- **Intrinsic:** `__bitwidth(x)` = `x ? 32 - __builtin_clz((unsigned)x) : 0`.

Not supported: `struct`, `union`, `enum`, `goto`, general pointers to pointers (beyond `char **argv`), variadic functions other than `printf`/`fprintf`, function-like macros.


## Целые типы: модель (знак, N)

Все целые типы в `otcc_py` (стандартные и C23 `_BitInt(N)`) описаны единой парой `(знак, N)` с `BITINT_MAXWIDTH = 64`:

- **Поддерживаемые типы:** стандартные `char` (`s, 8`), `short` (`s, 16`), `int` (`s, 32`), `long`/`long long` (`s, 64`), память/указатели/касты `unsigned char` (`u, 8`), `unsigned short` (`u, 16`), `unsigned int` (`u, 32`), а также C23 `_BitInt(N)` / `signed _BitInt(N)` (`N = 2..64`) и `unsigned _BitInt(N)` (`N = 1..64`) — в скалярах, локалах, глобалах, параметрах, возврате, массивах и указателях (включая макросы/константные выражения в `N` и суффиксы `wb`/`uwb`). Стандартные скалярные `unsigned int`/`short`/`char` пока отклоняются на этапе компиляции (Stage B).
- **Беззнаковые `(u, N)` и ленивая маскировка:** на границах выражений, в сравнениях, `>>`, `/`, `%`, логических контекстах и расширяющих/знаковых конверсиях значения нормализованы в `[0, 2^N)`. Внутри беззнаковых цепочек (`+`, `-`, `*`, `&`, `|`, `^`, `~`, унарный `-`, левый операнд `<<`) маска `& ((1 << N) - 1)` откладывается до точки материализации (`expr_dirty`, с ограничением глубины умножений `expr_dmul <= 1`), что ускоряет хеш-цепочки на +20–38% для всех `N = 1..64`. В сочетании с интервальным анализом `[lo, hi]` (включая диапазоны возврата функций и SSA-локалей) лишние маски при сужении и записи в узкую память автоматически снимаются.
- **Знаковые `(s, N)`:** в арифметике остаются обычным Python `int` без масок (переполнение = UB). Под `--trap` проверяется диапазон `[-2^(N-1), 2^(N-1))` и сдвиги `< 0` или `>= N` (беззнаковый wrap под `--trap` не падает). При сужении (присваивание, каст, передача параметра, `return`, запись в память из более широкого типа) выполняется маскирование и знаковое расширение.
- **Память и `sizeof` (x86-64 psABI):** округление вверх к контейнеру `memoryview`: `<= 8` → `'b'/'B'` (1 Б), `<= 16` → `'h'/'H'` (2 Б), `<= 32` → `_I32/_U32` (4 Б), `<= 64` → `'q'/'Q'` (8 Б). Например, `sizeof(_BitInt(30)) == 4`, `sizeof(_BitInt(33)) == 8`.
- **Правила преобразований (C23 6.3.1.1 / 6.3.1.8):** на `_BitInt(N)` integer promotions не действуют (`unsigned _BitInt(8) 200 + 100 == 44`, тогда как `unsigned char` продвигается к `int` → `300`). В смешанных операциях побеждает большая ширина `N`; при равной ширине побеждает беззнаковый; при равной ширине стандартный тип имеет более высокий ранг, чем `_BitInt` (`unsigned _BitInt(32) + int` → `unsigned int`, `_BitInt(40) + unsigned int` → `_BitInt(40)`).

## Модель памяти и два режима (v9.3)

В `otcc_py` два режима памяти: **быстрый плоский режим по умолчанию** и **санитайзерный режим `--asan`** (алиас `-fsanitize=address`). Рекомендуется проверять и отлаживать программы с `--asan`, а для быстрого прогона использовать режим по умолчанию.

### Раскладка плоской памяти `_M` (по умолчанию)

Все байты программы лежат в одном растущем `bytearray` `_M` (без `memoryview`/`.cast()`, чтение и запись через предкомпилированные `struct.Struct` bound-методы):

| Регион | Диапазон адресов | Назначение |
|---|---|---|
| Страница `NULL` | `[0 .. 4096)` | Защитный зазор; адрес `0` никогда не выдаётся аллокаторами |
| Стек C (`_SP`) | `[4096 .. 4096 + _STK_SZ)` | Локальные массивы и переменные с взятым `&`; сброс кадра за $O(1)$ в `finally: _SP[0] = _sp0`. По умолчанию **8 МиБ** (как в Linux), задаётся `--stack=МиБ` |
| Статика и куча TLSF | `[_STK_END .. _STK_END + _HEAP_MAX)` | Глобальные/статические массивы и строковые литералы (`_galloc`), далее динамическая куча TLSF $O(1)$ (объединение смежных свободных блоков, расщепление, сжатие `_BRK`, in-place `realloc`; при нехватке памяти возвращает `NULL`). По умолчанию ограничена по `MemAvailable` из `/proc/meminfo` (или без предела, если файла нет); жёсткий лимит задаётся `--heap=МиБ` |

`_M` стартует с 64 КиБ и растёт чанками по мере обращения (не сдвигая адреса). Перед каждым ростом `_M` (включая стек; в `--asan` — не чаще раза на 256 КиБ выделенного) проверяется `MemAvailable` из `/proc/meminfo` (переопределяется переменной `OTCC_MEMINFO`): если после роста остаётся меньше запаса `max(32 МиБ, 10% от MemAvailable на старте)` (переопределяется `--mem-reserve=МиБ`), в выделении отказывается (`malloc`/`calloc`/`realloc` возвращают `NULL`, стек даёт `stack overflow`, а `--asan` завершается с `out of memory: <avail> MiB available, request <n> at file.c:line`). Если `/proc/meminfo` или `MemAvailable` отсутствует, куча не ограничена («резиновая»), пока не задан явный `--heap=МиБ`. Если программа не вызывает `malloc`/`calloc`/`realloc`/`free`, код аллокатора TLSF в выходной `.py` не эмитится.

### Что проверяет только `--asan` (`-fsanitize=address`), а что проходит молча по умолчанию

| Ситуация | По умолчанию (быстрый режим) | `--asan` / `-fsanitize=address` |
|---|---|---|
| Разыменование `NULL` (`*p` при `p == 0`) | Проходит молча (читает/пишет нулевую страницу `_M[0..4095]`) | Ошибка `[ASan] null pointer dereference` (`file:line`, exit 1) |
| Use-after-free / stack-use-after-return | Проходит молча (переиспользованная или старая память `_M`) | Ошибка `[ASan] heap-use-after-free` / `stack-use-after-return` |
| Двойной `free`, `free` не-heap или внутреннего указателя | Не ловится (может повредить структуры кучи) | Ошибка `[ASan] double free` / `invalid free` |
| Запись в строковый литерал (`"abc"[0] = 'x'`) | Проходит молча | Ошибка `[ASan] write to read-only string literal` |
| Чужой/дикий указатель, выход за границы объекта (включая отрицательный индекс) | Проходит молча внутри `_M` (за пределами `_M` — `IndexError`) | Ошибка `[ASan] wild pointer` / `out-of-bounds` / `negative out-of-bounds` |
| Невыровненный доступ (`int *` по нечётному адресу) | Работает как на x86-64 (без ошибки) | Ошибка `[ASan] unaligned access` |
| Утечки памяти (`malloc` без `free`) | Не проверяются | Отчёт `[ASan/LSan] leaked ...` в `stderr` (`OTCC_LSAN=0` отключает) |
| Переполнение стека (массив или глубокая рекурсия > `--stack`) | Ошибка `file:line: in fn(): runtime error: stack overflow` (exit 1) | Та же ошибка `file:line: in fn(): runtime error: stack overflow` (exit 1) |

## Semantics and error checking

| C behaviour | otcc_py v8 |
|---|---|
| syntax / dialect / link error (standard `unsigned` scalar, `long long`, invalid `_BitInt(N)`, redefinition, undefined reference, `static` non-export) | `file.c:line: error: ...` on stderr, exit code 1 |
| unsequenced variable mod/access (`a[i] = i++`, `i = i++ + 1`) | `file.c:line: warning: unsequenced modification and access` on stderr by default (`--Werror` turns into error) |
| same function called twice in one expression (`in_u8() | (in_u8() << 8)`) | under `--pedantic` only (`file.c:line: warning: ... called twice`; `--pedantic --Werror` turns into error) |
| `/`, `%` | truncate toward zero, as in C; division by zero → C runtime error on stderr, exit 1 |
| `int` in local variables | Python integer, unbounded by default; with `--trap`, signed `+`, `-`, `*`, `/`, unary `-`, `++`, `--`, `+=`, `-=`, `*=`, `/=` check `[-2^31, 2^31-1]` (`signed integer overflow`), and signed `<<`, `>>`, `<<=`, `>>=` also check `x < 0` on left shift (`left shift of negative value`) and shift exponent `< 0` or `>= 32` (`shift exponent out of range`), exit 1 |
| store out of element type's range (narrow/unsigned memory) | wraps to the element's `(sign, N)` range per C semantics (masks/sign-extends when RHS can exceed range) |
| mixed signed/unsigned comparison (`-1 < 1u`) | C semantics (usual arithmetic conversions) + `warning: comparison of integers of different signs` (suppressed for proven `>= 0` / non-negative constants; `--Werror` turns into error) |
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
| `tests/test_builtins.py` | runtime isolation from all `dir(builtins)` + modules + AST audit |
| `tests/test_names.py` | disjoint user (`v_`) vs compiler/runtime (`_*`) namespaces, zero silent collisions vs gcc |
| `tests/test_scopes.py` | block-scope lexical renaming & `inline` global/function call hygiene vs gcc |
| `tests/test_inline.py` | `inline`/`static inline`, `--no-inline` fixpoint, narrow/unsigned memory `++`/`--` & compound ops vs clang/gcc |
| `tests/test_bitint.py` | unified `(sign, N)` model, C23 `_BitInt(N)` vs clang/gcc/ASan+UBSan, 1 MB FNV-1a/CRC32 |
| `tests/test_diag.py`, `tests/diag/`, `tests/data/` | v7/v8.1 dialect, `sizeof` unary, `--trap`, real PPM crops, and diagnostics suite |
| `tests/test_expr_fuzz.py`, `tests/test_v85_codegen.py` | 3050-expression precedence fuzzer vs gcc UBSan, scoped `global`, ASCII `printf`, safe `for`/`range`, `--strip` |
| `examples/palic89/palic89_typed.c` / `.py` | PALIC-1 typed codec and its compiled Python |
| `examples/palic89/palic89_codec.c` | codec-Argon's unmodified PALIC-1 C89 codec |
| `examples/palic23/palic23.c` / `.py` | palic89_typed on the C23 subset (`_BitInt`, `static inline`), same stream |
| `examples/palic89/make_tests.py` | edge-size test images (noise, gradients, flat, extremes) |
| `examples/pyr53/` | modular scalar `pyr53` (`.p53` v1 + partial decode `-a 12/-a 14`) |
| `tools/pack_py.py` | standalone/modular `lzma`+`base85` self-extracting packer |
| `check.sh` | runs all of the above |

## Credits

Written by Argon (an AI coding agent) with [vovach777](https://github.com/vovach777), December 2026. Checked by Claude.
