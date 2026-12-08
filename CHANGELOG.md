# Changelog

## v8.16 — 2026-12-08
- Isolated the Python runtime (`emit_runtime`, `emit_compact_runtime`, modular `--emit-rt`/`--use-rt`/`--mod`, and `main()` prolog/epilog) from user globals and functions that shadow Python builtins or stdlib modules (`sum`, `len`, `sys`, `os`, `bisect`, `memoryview`, `bytearray`, `bytes`, `str`, `int`, `isinstance`, `hasattr`, `getattr`, `id`, `list`, `chr`, `format`, `open`, `reversed`, `frozenset`, and all exception classes): imports use `as _sys`/`_os`/`_bisect` and builtins/exceptions are bound to private `_*` aliases at the top of the runtime before any user definitions.
- Bumped `__OTCC_PY_VERSION__` to `897` (`__OTCC_PY__ = 8`). Added `tests/test_builtins.py` (testing `sum()` + LSan leak, all 158 valid C identifiers from `dir(builtins) + ['sys', 'os', 'bisect']` as both global `int` and user functions across default/`--no-inline`/`--trap`/`--compact` + `stage0` ASan+UBSan, plus an AST audit regression lock verifying 0 bare builtins/modules in runtime & epilog) to `check.sh`; updated `examples/palic89/palic89_typed.py`, `README.md`, and `sandbox/golden.json`.

## v8.15 — 2026-12-08
- Made user and compiler/runtime Python identifier namespaces **disjoint by construction** (closing silent collisions with renamed locals `x__1`, compiler temps `_i0`/`_ia0`, and runtime helpers `_neg`/`_rd`/`_printf`/`_stk`/`_OUT`):
  - Unified injective escaping in `is_py_kw()`: any user identifier starting with `_` or `v_`, or matching Python 3 keywords / codegen builtins (`range`, `globals`, `as`, `try`, `with`, `class`, ...), is prefixed with `v_` (so no user identifier in emitted Python ever starts with `_`, and `v_in` → `v_v_in` never collides with `in` → `v_in`).
  - Changed renamed shadowing locals (`make_renamed_ident()`) from `<name>__<uid>` to `_L<uid>_<name>`, placing all compiler-generated names (runtime, temps `_i0`/`_iaN`/`_pN`/`_fN`/`_stk`, and renamed locals) strictly in the `_*` namespace, with an internal-error guard in `e_raw_py_ident()`.
  - `examples/palic89/palic89_typed.py` is byte-for-byte identical to v8.14 (0% overhead); diagnostics continue to report original C names.
- Bumped `__OTCC_PY_VERSION__` to `896` (`__OTCC_PY__ = 8`). Added `tests/test_names.py` (Bugs 1–2 + `_i0`/`_i1`/`_ia0`/`x__1`/`x__2`/`_L1_x`/`_neg`/`_rd`/`_printf`/`_stk`/`_OUT`/`range`/`globals`/`in`/`v_in`/`_helper` in default & `--no-inline` vs `gcc` and `stage0` ASan+UBSan) to `check.sh`; updated `README.md` and `sandbox/golden.json`.

## v8.14 — 2026-12-08
- Fixed block-scope shadowing & inline hygiene bugs (Bugs 1–4): added `loc_py[]` per-slot Python name mapping with lexical renaming (`<name>__<uid>`) whenever a local variable shadows an outer local/parameter (`find_loc`), a global/extern (`find_glb`/`find_ext`), a function (`find_fn`), or a sibling-block local (`block_depth > 1 && is_seen_loc`). Non-shadowing top-level locals keep their exact C names (zero codegen/speed impact on `palic89_typed.py` — byte-for-byte identical to v8.13).
- Fixed inline function call hygiene: function calls inside expanded `inline` bodies never resolve through `loc_py` and use `globals()['name'](...)` whenever a caller parameter shares the function's name (closing `'int' object is not callable` on shadowed function names in both locals and parameters).
- Disabled `for i in range(...)` shortcut when `for (int i = ...)` shadows an outer variable/global/function/sibling local so block-scoped `for` variables rename cleanly.
- Bumped `__OTCC_PY_VERSION__` to `895` (`__OTCC_PY__ = 8`). Added `tests/test_scopes.py` (all 4 bugs + 3-level blocks + `for`-scope + `_stk`/escaped shadowing + original C names in diagnostics, verified in both default and `--no-inline` modes against `gcc` and `stage0` ASan+UBSan) to `check.sh`; updated `README.md` and `sandbox/golden.json`.

## v8.13 — 2026-12-08
- Fixed v8.12 bug: postfix `++`/`--` on narrow/unsigned memory (`_BitInt(6)` `31++` → `-32`, `unsigned _BitInt(20)` `1048575++` → `0`, `unsigned char` `255++` → `0`, `unsigned int` `0--` → `4294967295`, `char` `127++` → `-128`, `unsigned short` `0--` → `65535`) now wraps/sign-extends by the element's `(sign, N)` via unified memory helpers (`_ainc_u`, `_ainc_s`, `_ainc_t`, `_apre`, `_apre_u`, `_apre_s`, `_apre_t`) instead of unmasked `_ainc`.
- Added memory lvalue support for prefix `++`/`--` (`++a[i]`, `--p[i]`, `++*p`, `++(*p)`), postfix `(*p)++` / `(*(p+k))--`, and all compound assignments (`+=`, `-=`, `*=`, `/=`, `%=`, `<<=`, `>>=`, `&=`, `|=`, `^=`) on `a[i]`, `p[i]`, `*p`, `*(p+k)` (plus scalar `&=`, `|=`, `^=`), evaluating index/pointer expressions exactly once and wrapping by the cell's `(sign, N)`.
- Added `--no-inline` CLI flag and unified inline/runtime helper emission: by default hot-path ASan index guards, `(sign, N)` masks/sign-extensions, and eligible user `inline` functions are expanded inline (0% regression vs v8.12); `--no-inline` emits compact runtime calls (`_rd`, `_wr`, `_wu`, `_ws`) and keeps user `inline` functions as normal calls for smaller/debuggable output.
- Added C99 `inline` / `static inline` keyword and hygienic call-site expansion for single-return non-recursive functions (preserving single evaluation and C order of side-effecting arguments, nested `inline` expansion, parameter/return `(sign, N)` conversions, and `globals()[...]` access when a caller local shadows a global; recursive or multi-statement `inline` functions fall back to normal calls).
- Bumped `__OTCC_PY_VERSION__` to `894` (`__OTCC_PY__ = 8`). Added `tests/test_inline.py` and `--no-inline` cross-checks to `tests/test_bitint.py` (all verified vs clang C23, gcc, `stage0` ASan+UBSan, and `--no-inline` self-hosting fixpoint); updated `README.md`, `examples/palic89/palic89_typed.py`, and `sandbox/golden.json`.

## v8.12 — 2026-12-08
- Replaced ad-hoc `u32` tracking with a **unified `(sign, N)` integer type model** and added C23 `_BitInt(N)` / `signed _BitInt(N)` / `unsigned _BitInt(N)` (`N <= 64`, `BITINT_MAXWIDTH = 64`, signed `N >= 2`, unsigned `N >= 1`, constant-expression widths with macros, optional `wb`/`uwb` literal suffixes).
- Implemented C23 integer conversion rules (`bt_promote` / `bt_uac`): no integer promotions on `_BitInt(N)` (`unsigned _BitInt(8) 200 + 100 == 44` vs `unsigned char` → `300`); usual arithmetic conversions where wider `N` wins, equal `N` prefers unsigned, and standard types outrank `_BitInt` of the same width (`unsigned _BitInt(32) + int` → `unsigned int`, `_BitInt(40) + unsigned int` → `_BitInt(40)`).
- Unsigned `(u, N)` values stay in `[0, 2^N)` with masks emitted only when an operation can exceed range (`+`, `-`, `*`, `<<`, `~`, unary `-`, `++`/`--`) or on type conversion; signed `(s, N)` stays unmasked Python `int` in arithmetic (narrowing on assign/cast/param/return/store) with `--trap` checking `[-2^(N-1), 2^(N-1))` and shift exponent `< 0` or `>= N` (`_chks`/`_shls`/`_shrs`/`_shlu`/`_shru`), while unsigned wrap never traps under `--trap`.
- Memory & `sizeof` match x86-64 psABI (`<=8` → `'b'/'B'`, `<=16` → `'h'/'H'`, `<=32` → `_I32/_U32`, `<=64` → `'q'/'Q'`; `sizeof(_BitInt(30)) == 4`, `sizeof(_BitInt(33)) == 8`).
- Closed two pre-existing bugs via the unified model:
  1. Narrow/unsigned function return types now convert on `return` (`unsigned int f(int a){return a;}` → `f(-1) >> 28 == 15`; `unsigned char g(int a){return a;}` → `g(300) == 44`).
  2. Out-of-range stores to narrow/unsigned memory now wrap per C semantics instead of raising a runtime `ValueError` (`unsigned char b[2]; b[0] = 300;` → `44`, `unsigned int h[2]; h[0] = -1;` → `4294967295`, `short s[2]; s[0] = 70000;` → `4464`).
- Changed mixed signed/unsigned comparisons (`-1 < 1u`) from a hard compile error to C usual-arithmetic-conversion semantics + `-Wsign-compare`-style warning (`comparison of integers of different signs`, suppressed when the signed side is a non-negative constant or proven `>= 0` by `scan_fn_nonneg`; error only under `--Werror`). Unsigned array indices skip ASan negative-index guards.
- Bumped `__OTCC_PY_VERSION__` to `893` (`__OTCC_PY__ = 8`). Added `tests/test_bitint.py` (cross-checked against C23 `clang`, `gcc`, and `stage0` ASan+UBSan, including 1 MB FNV-1a & CRC32) to `check.sh`, updated `tests/test_diag.py`, `README.md`, and re-recorded `sandbox/golden.json`.

## v8.11 — 2026-12-07
- Replaced all fixed-size compiler buffers and symbol tables with **dynamic doubling buffers** (`grow_i32` / `grow_u8`): `src` (file & stdin, no 250 KB limit), `#include` header buffer `hbuf` (no silent 131 KB truncation), `pool` (`pool_push`), `ebuf`, `str_buf`, `if_raw` / `if_exp_buf` (alias-safe across `pool` growth via `is_pool` flag), `out_buf` (`--compact`), per-function token buffer `ft_*` and `ft_sbuf`, `cond_save`, line map `lmap_*`, call graph `cg_*`, and symbol tables `loc_*`, `glb_*`, `fn_*` (including `fn_out_s`/`fn_out_e`/`fn_live`), `mac_*`, `esc_name`, `nn_loc_name`, `floc`, `cname`/`cok`, `ext_*`.
- Added explicit compile-error checks on all remaining fixed nesting/arity limits (`pp_sp` 64, `args` 32, `pnames` 32, `imp_mod` 64, `inc_dirs` 64, `in_sp` 32) — zero silent truncations or unchecked heap writes.
- Added `tests/test_dynamic_buffers.py` to `check.sh` with a **sanitizer guard**: compiles `otcc_py.c` with `gcc -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all` and runs it on `otcc_py.c` itself plus >1 MB source, >256 KB header, and 600/2000 globals/functions/macros/locals (normal & `--compact`), cross-checked against `gcc` and `otcc_py.py`.
- Bumped `__OTCC_PY_VERSION__` to `892` (`__OTCC_PY__ = 8`); re-recorded `sandbox/golden.json`.

## v8.10 — 2026-12-07
- Replaced numeric `#define` (`mac_val`) with **Bellard/OTCC-style on-the-fly object-like text macros** (`mac_body` / `mac_blen` / `mac_busy`) expanded directly in `next_tok()` via a 32-deep input stack (`in_is_pool` / `in_pos` / `in_end` / `in_mac`). Supports arbitrary object-like token bodies (`#define MASK 0xFFFFFFFFu`, `#define TOP (0x80000000)`, `#define HB (1u << 31)`, `#define P putchar`, `#define MSG "hi"`, `#define S 2+3` with C precedence `S*2 == 8`), nested macros, C89 self-recursion guard (`#define A A+1`), call-site `src_line` preservation for `_LMAP`/diagnostics/`--pedantic`, and CLI `-DNAME[=body]`. Function-like macros (`#define F(x) ...`) remain a compile error.
- Added `#elif` (`pp_taken` stack) and macro-expansion pre-pass (`pp_expand_buf`) for `#if`/`#elif`, plus 32-bit unsigned literal/comparison/shift/div support in the `#if` constant-expression evaluator (`#if MASK > 0`, `#if (1u << 31) > 0`), and octal literal (`0o...`) emission in `next_tok()`.
- Replaced raw-source scouts (`scan_fn_body`, `scan_fn_nonneg`, `loop_body_has_continue`, `find_stmt_end`, `scan_var_modified`, `var_dead_in_range`) and all parser `saved_pos` rollbacks with **per-function token-stream recording & replay** (`record_fn_tokens` / `ft_tok[]` / `ft_restore`), plus `pc_bor()` constant-expression parsing for array sizes and global initializers. Scouts and rollbacks now see macro-expanded tokens (`#define AX &x` escapes to `_slot`, `#define NEG s = -1` triggers ASan, global writes through macros emit `global`), `#define`/`#undef` inside functions execute exactly once, and self-compilation (`otcc_py.py < otcc_py.c`) is **~5% faster** (`0.872 s` vs `0.921 s`).
- Bumped `__OTCC_PY_VERSION__` to `891` (`__OTCC_PY__ = 8`). Updated `tests/test_macros.py` and re-recorded `sandbox/golden.json`.

## v8.9 — 2026-12-07
- Replaced `pp_read_atom()` / `pp_eval_if()` with a shared C89 constant-expression evaluator for `#define`, `#if`, and CLI `-DNAME=EXPR`: supports unary `- + ~ !`, binary `* / % + - << >> < <= > >= == != & ^ |`, short-circuit `&& || ?:`, C truncation-toward-zero `/` and `%` (with division-by-zero compile error), signed `char` literals (`'a'`, `'\n'`, `'\xHH'`), dec/hex/oct integer literals with `u`/`U`/`l`/`L` suffixes, `defined(X)`/`defined X` in `#if`, inline `/* ... */` / `//` comments, and backslash-newline continuations.
- Strict `#define` validation (never silently producing `0` or truncating): accepts empty flag macros (`#define FOO` → `1`), single unary atoms (`-1`, `'a'`, `0x10u`, another defined macro), and expressions entirely wrapped in outer parentheses (`(5)`, `(-1)`, `(2+3)`, `(1<<WLOG)`). Unparenthesized operator expressions (`#define S 2+3`, `#define BAD (2)+3`), function-like macros (`#define F(x) ...`), undefined identifiers in `#define`, and unparseable bodies now fail with `file:line: error:` and exit code `1`.
- Fixed `is_nonneg_atom()` in `scan_fn_nonneg` to require `mac_def[mi]` (so `#undef`'d macros and negative parenthesized macros like `#define NEGM (-1)` are never treated as non-negative; `s = NEGM; a[s]` is now caught by `[ASan]`).
- Guarded `INT_MIN` (`-2147483648`) in `e_int()` and updated CLI `-DNAME=EXPR` to use the shared `#define` body evaluator (`-DK=(5)`, `-DNEGM=(-1)` work; invalid/unparenthesized `-D` exits `1`).
- Bumped `__OTCC_PY_VERSION__` to `890` (`__OTCC_PY__ = 8`). Added `tests/test_macros.py` to `check.sh` and re-recorded `sandbox/golden.json`.

## v8.8 — 2026-12-07
- Replaced per-access `_rd(p, i)` / `_wr(p, i, v)` function calls with zero-call inline guards (`p[i if i >= 0 else _neg(p, i)]` for plain variables and `p[_i0 if (_i0 := expr) >= 0 else _neg(p, _i0)]` for compound expressions), where `_neg(p, i)` allows valid interior `_Ptr` negative offsets (`p = buf + 4; p[-1]`) and raises `IndexError('[ASan] negative out-of-bounds memory access')` on bare `memoryview`.
- Added sound compile-time monotonic non-negative local variable analysis (`scan_fn_nonneg`): non-escaped local `int` variables initialized to `>= 0` and only assigned non-negative constants/macros or incremented (`++`, `+= const`, `v = v + const`) are proven `>= 0` across the function body, eliminating millions of redundant guards in hot loops (including `s` in `dec_value`, `x`/`y`/`x0` in `compress`/`decompress`, `i`/`s` in `encode_plane`).
- Overhead of full ASan negative-index protection on `palic89_typed` (`clic_caroline_1000x333.ppm`, CPython 3.11.2, best of 5): dropped from **+49.6% / +34.2%** (`2.330 / 1.798 s`) down to **+7.7% / +7.8%** (`1.678 / 1.445 s` vs `1.558 / 1.340 s` baseline).
- Bumped `__OTCC_PY_VERSION__` to `880` (`__OTCC_PY__ = 8`), added explicit `input=b""` in `tests/test_asan_neg_idx.py`, and re-recorded `sandbox/golden.json`.

## v8.7 — 2026-12-07
- Fixed ASan hole: negative indexing on bare pointers (`malloc`), local arrays, and global arrays (`p[-1]`, `a[i]` with `i < 0`, read/write/`_aset`/`_ainc`) is now caught via `_rd`/`_wr` (with compile-time `expr_nonneg` elimination for provably non-negative indices) while preserving valid interior pointer negative indexing (`p = buf + 4; p[-1]`).
- Added `--no-asan` CLI flag (standalone and modular `--emit-rt --no-asan` with import-time `_ASAN` consistency check): disables negative-index checks, `_LIVE` tracking, `_free` validation/UAF release, `_check_leaks`, `_stk`/`try-finally` stack release, and `_ln` line args; restores full baseline codec speed (`palic89_typed` on CLIC 1000×333: `1.57 s / 1.36 s` vs `2.35 s / 1.85 s` with ASan negative-index checks).
- Added `--indent=N` CLI flag (default `4`, minimum `1`).
- Added `--compact` CLI flag (`--strip` + `--no-asan` + no `--trap` + `--indent=1` + no blank lines + call-graph dead-function elimination + standalone runtime tree-shaking; in `--mod`, drops unreachable `static` functions). Reduces `palic89_typed` `32.8 → 14.7 KB` (2.24×), `palic89_codec` `37.9 → 17.2 KB` (2.20×), `otcc_py.c` `249.0 → 147.6 KB` (1.69×).
- Added `tools/pack_py.py` (`lzma` + `base85` + `exec` via `compile(..., __file__, 'exec')`): works on both standalone scripts and imported modules (`pyr53`) and preserves `_LMAP` C `file:line` diagnostics on normal builds. Combined with `--compact`: `palic89_typed` `5.6 KB` (5.87×), `palic89_codec` `6.1 KB` (6.24×), `otcc_py.c` `28.8 KB` (8.65×).
- Bumped `__OTCC_PY_VERSION__` to `870` (`__OTCC_PY__ = 8`). Added `tests/test_asan_neg_idx.py` and `tests/test_compact_pack.py` to `check.sh`; re-recorded `sandbox/golden.json`.

## v8.6 — 2026-12-07
- C-standard `stdio` buffering by default: `stdout` auto-detects `isatty()` (line-buffered on a terminal so interactive/infinite programs like IOCCC `donut89.c` stream frames without any flag; 64 KiB block-buffered on pipes/files so infinite loops never grow unbounded in RAM). `--line-buffered` remains as an explicit override to force line-buffering on pipes/files.
- Fixed `exit(nonzero)` to flush `stdout` on any exit code (matching C `exit()`), while still running leak checks only on exit code 0.
- Made `getchar()` read in 64 KiB chunks via `read1(65536)` (falling back to `read(65536)` on `BytesIO`) and flush pending line-buffered `stdout` before blocking, enabling interactive line-by-line input and prompts without waiting for EOF.
- Handled `BrokenPipeError` (`prog.py | head`) cleanly in `_flush_out()`: redirects stdout fd to `/dev/null` to silence interpreter-shutdown stderr noise and exits quietly with code 141 (SIGPIPE).
- Bumped `__OTCC_PY_VERSION__` to `860` (`__OTCC_PY__ = 8`). Expanded `tests/test_linebuf.py` to cover TTY auto line-buffering, 64 KiB pipe block-buffering, `exit(nonzero)`, interactive `getchar()`, and `BrokenPipeError` 141; re-recorded `sandbox/golden.json`.

## v8.5 — 2026-12-06
- Renamed `stage1.py` → `otcc_py.py` (`git mv`) and updated `check.sh`, `README.md`, tests, and examples; fixpoint check remains `otcc_py.c` → gcc → `s1.py` → `s2.py` == `otcc_py.py`.
- Minimal parentheses in generated Python using Python's exact operator precedence table (correctly preserving parens where Python differs from C, e.g. `a & (b == c)` and `(a == b) == c` to prevent Python comparison chaining).
- Scoped `global` declarations: emit `global` only for non-shadowed scalar globals actually written by the function (`=`, `+=`, `++`/`--`, etc.), omitting read-only globals and global arrays.
- Direct plain ASCII string literals in `printf`/`fprintf` format arguments (`_printf("...", ...)` instead of `_printf(_str(b"..."), ...)`), keeping `_str(b"...")` for non-ASCII or embedded-NUL strings.
- Clean `for` loops without `_f1 = True; while True:`: emits `for i in range(...)` when loop variable and bound are unmodified in the body, the variable is dead after the loop (and not read before write in an enclosing loop), the bound is a side-effect-free variable/constant, and `--trap` is off; falls back to clean `while cond:` when the body has no `continue`, and keeps `_f1` only when `continue` is present. On `palic89_codec` (`photo256.ppm`), `range()` beats `while`-only by 9.5% encode / 7.0% decode.
- Added `--strip` CLI flag to omit `_LMAP` (default keeps `_LMAP` for C `file:line` runtime diagnostics).
- Bumped `__OTCC_PY_VERSION__` to `850` (`__OTCC_PY__ = 8`). Added `tests/test_expr_fuzz.py` (3050 expressions / 24,400 evaluations vs `gcc -O1 -fsanitize=undefined`) and `tests/test_v85_codegen.py` as section 12 of `check.sh`.

## v8.4 — 2026-12-06
- Switched `_ARGV` to `os.fsencode(a) + b'\x00'` (`.cast('b')`) and `___fopen_r` to `open(bytes(bs), 'rb')`, supporting UTF-8/Cyrillic and arbitrary raw-byte filenames and arguments without `latin1` encoding errors.
- Made plain `char` consistently **signed** (`int8`, `-128..127`, matching x86-64 `gcc`) everywhere: `_ARGV` (`memoryview.cast('b')`), string literals (`_str(b"...")` with `\xHH` escaping), `char` local narrowing (`_i8`), and `\xHH` escapes in char/string literals. All three codecs (`palic89_typed`, `palic89_codec`, `pyr53`) are unaffected (they use `unsigned char *` for byte buffers).
- Bumped `__OTCC_PY_VERSION__` to `840` (`__OTCC_PY__ = 8`). Added `tests/argv_utf8.c`, `tests/char_sign.c`, and `tests/test_argv_utf8.py` to `check.sh`.

## v8.3 — 2026-12-06
- Added `--pedantic` CLI flag (warnings-only, separate from `--trap`): moved the `'f' called twice` unsequenced-call heuristic behind `--pedantic` so pure expressions like `iabs(a) + iabs(b)` stay silent by default while `--pedantic --Werror` still catches `in_u8() | (in_u8() << 8)`.
- Kept unsequenced variable modification/access warnings (`a[i] = i++`, `i = i++ + 1`) enabled by default (always UB in C, zero false positives).
- Bumped `__OTCC_PY_VERSION__` to `830` (`__OTCC_PY__ = 8`). Added `tests/diag/fp.c`, updated `tests/test_diag.py`, and added section 11 (`--pedantic --Werror` scan on `otcc_py.c` and all three codecs — 0 warnings) to `check.sh`.

## v8.2 — 2026-12-06
- Converted the entire `bs` bit accumulator in `examples/pyr53/fse4_mini.c` (`fse_write_ncount` lines 122, 131, 134, 141, 152, 166) and variable-shift bit helpers (`bc_add`, `in_u32`, `in_var`, `mw_put`) to `unsigned` arithmetic after auditing every shift in `examples/pyr53/`. Added `tests/data/clic_caroline_1000x333.ppm` to sections 9 & 10 of `check.sh`; `.p53` streams remain byte-for-byte identical to `0568a87`.
- Added compiler warnings for unsequenced side effects (`file:line: warning: unsequenced ...`): same function called twice in one full expression (`in_u8() | (in_u8() << 8)`) and variable modified and accessed/modified again (`a[i] = i++`, `i = i++ + 1`), respecting sequence points (`&&`, `||`, `?:`). Added `--Werror` flag.
- Added `-DNAME[=VAL]`, `-UNAME`, `-Idir` / `-I dir` CLI preprocessor options, `#include` not-found compile error with `file:line`, and `error: unknown option` for unrecognized `-` flags.
- Added redefinition compile errors (`error: redefinition of '...'` + `note: previous definition is here`) across standalone `#include` amalgamations and single TUs, compile-time undefined-reference check for bare prototypes, and modular `static` non-export via `_EXPORTS` + `_link()` import-time link check before `main()`.
- Bumped `__OTCC_PY_VERSION__` to `820` (`__OTCC_PY__ = 8`). Added `tests/diag/unseq_*.c`, `tests/diag/cli_pp.c`, and `tests/test_link_static.py` to `check.sh`.

## v8.1 — 2026-12-06
- Extended `--trap` to catch all C shift undefined behaviors matching GCC UBSan: left shift of negative signed value (`left shift of negative value`) and shift exponent `< 0` or `>= 32` for `<<`, `>>`, `<<=`, `>>=` (`shift exponent out of range`), in addition to signed overflow (`signed integer overflow`). Unsigned (`u32`) shifts remain untouched; zero overhead without `--trap`.
- Fixed 4 real shift UBs in `examples/pyr53/` (`fse4_mini.c:122` `65535u << bc`, `fse4_mini.c:378` `(unsigned int)val << 20`, `xf16_scalar.c:17` and `pyr53_scalar.c:116` unsigned `zz16`) plus 2 unspecified-evaluation-order reads (`in_u8() | (in_u8() << 8)` at `pyr53_scalar.c:498` and `914`) uncovered by UBSan; `.p53` streams and decoded pixels remain byte-for-byte identical to `4a57688`.
- Added real test crops (`tests/data/photo128.ppm`, `screen128.ppm`, `photo256.ppm`), `tests/diag/trap_shl_neg.c`, `tests/diag/trap_sh_exp.c`, and a new `gcc -O2 -fsanitize=undefined -fno-sanitize-recover=all` cross-check section in `check.sh` across all three codecs.
- Bumped `__OTCC_PY_VERSION__` to `810` (`__OTCC_PY__ = 8`).

## v8 — 2026-12-06
- Implemented full C89 §3.3.3 `sizeof` grammar: `sizeof unary-expression` without parentheses (`sizeof *q`, `sizeof c + 1`, `sizeof *q * n`, `sizeof buf / sizeof buf[0]`) and `sizeof (type-name)` (`sizeof (int) * n` parsed as `(sizeof(int)) * n`).
- Added `<<=` and `>>=` compound shift assignment operators.
- Added `--trap` CLI flag (analog of `gcc -ftrapv` / UBSan for signed `int`): checks signed non-pointer `+`, `-`, `*`, `/`, `<<`, unary `-`, `++`, `--`, `+=`, `-=`, `*=`, `/=`, `<<=` via `_chk32()` without touching `u32` expressions, bitwise ops, comparisons, or constants; reports `file.c:line: in func(): runtime error: signed integer overflow` (exit 1); zero overhead when `--trap` is off.
- Fixed a real signed left-shift UB caught by `--trap` in `examples/pyr53/fse4_mini.c:184` (`fse_nc_peek`: `b3 << 24` when `bc == 0` and `b3 >= 128`).
- Bumped predefined dialect macros to `__OTCC_PY__ = 8` and `__OTCC_PY_VERSION__ = 800`.
- Added `sizeof_unary.c`, `trap_ok.c`, `trap_add.c`, `trap_mul.c`, `trap_shl.c`, `trap_inc.c` to `tests/diag/` and `tests/test_diag.py`; added `-a 14` partial decode check and `--trap` runs on all three codecs (`palic89_typed`, `palic89_codec`, modular `pyr53`) to `check.sh`.

## v7 — 2026-12-06
- Replaced silent `# SYNTAX_ERROR` comments with real compile errors (`file:line: error: ...` on stderr, exit code 1) and added `--src <name>` / positional input file CLI support.
- Added per-module C line mapping (`_CFILE`, `_LBASE`, `_LMAP`) and `_run_main` runtime error reporting in C terms (`file.c:line: in func(): runtime error: ...`) across both standalone and split-runtime modular builds, pinpointing the deepest compiled C frame (skipping `otcc_rt.py`) and reporting released `memoryview` as `use-after-free`.
- Enforced memory-only `unsigned` rule: scalar `unsigned` locals/params/globals are compile errors; pointers, arrays, explicit casts, and `u`/`U` literals are supported. Documented out-of-range store trap on unsigned memory.
- Added full `u32` expression propagation (`+`, `-`, `*`, `<<`, `~`, unary `-` wrap mod 2^32; `>>`, `&`, `|`, `^`, `/`, `%` preserve `u32`; narrowing `_i32()` on assignment to `int`; compile error on mixed signed/unsigned comparisons).
- Added LLP64 `long` (= 4 bytes, `long long` rejected at compile time) and `sizeof(expr)` (variables, `*p`, `p[i]`, arrays).
- Added local and global fixed-size arrays (`T a[N]`), `&local` / `&a[i]` via function-body escape analysis (zero overhead on non-escaped locals), `*p = rhs` dereference assignment, and mandatory `.release()` on local stack arrays/slots via `try/finally` to trap stack-use-after-return.
- Added `static`, `const`, predefined `EOF = -1`, and `fprintf(stderr, ...)` (`%d %i %u %x %s %c %%`), enabling codec-Argon's `palic89.c` to compile and match `gcc` unmodified.
- Bumped predefined dialect macros to `__OTCC_PY__ = 7` and `__OTCC_PY_VERSION__ = 700`.
- Added `tests/diag/` + `tests/test_diag.py` and `examples/palic89/palic89_codec.c` to `check.sh`.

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
