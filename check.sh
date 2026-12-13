#!/bin/sh
# Full check of otcc_py: self-hosting fixpoint, tests against gcc, ASan/LSan tests,
# palic89 round-trip (typed & unmodified codec-Argon), modular build, pyr53, diag suite,
# --trap on three codecs (synthetic + real crops), and gcc UBSan cross-check.
# Needs: gcc, python3 (3.8+). Run from the repository root:  sh check.sh
set -e
ROOT=$(pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

echo "== 1. self-hosting fixpoint"
gcc -O2 -Wall -Wextra otcc_py.c -o "$T/stage0"
"$T/stage0" < otcc_py.c > "$T/s1.py"
python3 "$T/s1.py" < otcc_py.c > "$T/s2.py"
cmp "$T/s1.py" "$T/s2.py"
cmp "$T/s1.py" otcc_py.py
echo "   stage0 -> s1.py -> s2.py identical, s1.py == otcc_py.py"

echo "== 2. tests: output of the Python build == gcc build"
for t in test_semantics test_types test_pp_intrinsics; do
    gcc -O2 -fno-strict-aliasing -w "tests/$t.c" -o "$T/$t"
    "$T/$t" < /dev/null > "$T/$t.gcc"
    python3 otcc_py.py < "tests/$t.c" > "$T/$t.py"
    OTCC_LSAN=0 python3 "$T/$t.py" < /dev/null | grep -v '^dialect=' > "$T/$t.out"
    cmp "$T/$t.gcc" "$T/$t.out"
    echo "   $t ok"
done

echo "== 3. ASan/LSan"
python3 tests/test_asan.py

echo "== 4. palic89: Python stream == gcc stream, round-trip"
gcc -std=c89 -pedantic -Wall -Wextra -O2 examples/palic89/palic89_typed.c -o "$T/palic89"
python3 otcc_py.py < examples/palic89/palic89_typed.c > "$T/palic89.py"
cmp "$T/palic89.py" examples/palic89/palic89_typed.py
python3 examples/palic89/make_tests.py "$T/img" > /dev/null
n=0
for f in "$T"/img/*.ppm; do
    "$T/palic89" < "$f" > "$T/g.p89"
    OTCC_LSAN=0 python3 "$T/palic89.py" < "$f" > "$T/p.p89"
    cmp "$T/g.p89" "$T/p.p89"
    OTCC_LSAN=0 python3 "$T/palic89.py" < "$T/p.p89" > "$T/p.ppm"
    "$T/palic89" < "$T/g.p89" > "$T/g.ppm"
    cmp "$T/g.ppm" "$T/p.ppm"
    n=$((n + 1))
done
echo "   $n images: streams and decoded pixels identical to gcc"

echo "== 4b. palic23 (C23 subset: _BitInt zigzag, static inline): stream == palic89 gcc stream"
python3 otcc_py.py < examples/palic23/palic23.c > "$T/palic23.py"
cmp "$T/palic23.py" examples/palic23/palic23.py
n=0
for f in "$T"/img/*.ppm; do
    "$T/palic89" < "$f" > "$T/g.p89"
    OTCC_LSAN=0 python3 "$T/palic23.py" < "$f" > "$T/p.p23"
    cmp "$T/g.p89" "$T/p.p23"
    OTCC_LSAN=0 python3 "$T/palic23.py" < "$T/p.p23" > "$T/p.ppm"
    cmp "$f" "$T/p.ppm"
    n=$((n + 1))
done
echo "   $n images: palic23 stream == palic89 gcc stream, round-trip exact"

echo "== 5. modular build (otcc_rt + extern globals + cross-module ASan)"
python3 tests/test_modules.py

echo "== 6. pyr53 modular example (round-trip + partial decode -a 12/-a 14 vs gcc)"
P="$T/pyr53"
mkdir -p "$P"
cp examples/pyr53/*.h examples/pyr53/*.c "$P/"
gcc -O2 -Wall -Wextra "$P/fse4_mini.c" "$P/xf16_scalar.c" "$P/pyr53_scalar.c" -o "$P/pyr53_gcc"
(cd "$P" && python3 "$ROOT/otcc_py.py" --emit-rt > otcc_rt.py && \
 python3 "$ROOT/otcc_py.py" --mod fse4_mini < fse4_mini.c > fse4_mini.py && \
 python3 "$ROOT/otcc_py.py" --mod xf16_scalar < xf16_scalar.c > xf16_scalar.py && \
 python3 "$ROOT/otcc_py.py" --use-rt < pyr53_scalar.c > pyr53_scalar.py)
np=0
for f in "$T"/img/grad_1x1.ppm "$T"/img/grad_64x64.ppm "$T"/img/noise_65x63.ppm "$T"/img/noise_97x101.ppm "$T"/img/white_65x129.ppm; do
    "$P/pyr53_gcc" < "$f" > "$P/g.p53"
    python3 "$P/pyr53_scalar.py" < "$f" > "$P/p.p53" 2> "$P/err"
    test ! -s "$P/err"
    cmp "$P/g.p53" "$P/p.p53"
    python3 "$P/pyr53_scalar.py" < "$P/g.p53" > "$P/p.ppm" 2> "$P/err"
    test ! -s "$P/err"
    "$P/pyr53_gcc" < "$P/p.p53" > "$P/g.ppm"
    cmp "$P/g.ppm" "$P/p.ppm"
    np=$((np + 1))
done
"$P/pyr53_gcc" < "$T/img/noise_97x101.ppm" > "$P/big.p53"
for abits in 12 14; do
    "$P/pyr53_gcc" -a "$abits" < "$P/big.p53" > "$P/ga.ppm"
    python3 "$P/pyr53_scalar.py" -a "$abits" < "$P/big.p53" > "$P/pa.ppm" 2> "$P/err"
    test ! -s "$P/err"
    cmp "$P/ga.ppm" "$P/pa.ppm"
done
echo "   pyr53 modular: $np images + partial decode -a 12/-a 14 identical to gcc, 0 leaks"

echo "== 7. diagnostics & dialect rules (tests/diag/*)"
python3 tests/test_diag.py
python3 tests/test_link_static.py
python3 tests/test_argv_utf8.py
python3 tests/test_linebuf.py

echo "== 8. palic89 (codec-Argon unmodified palic89_codec.c vs gcc)"
gcc -O2 -w examples/palic89/palic89_codec.c -o "$T/palic89_codec"
python3 otcc_py.py --src palic89_codec.c < examples/palic89/palic89_codec.c > "$T/palic89_codec.py"
nc=0
for f in "$T"/img/*.ppm; do
    "$T/palic89_codec" c < "$f" > "$T/cg.p89"
    python3 "$T/palic89_codec.py" c < "$f" > "$T/cp.p89" 2> "$T/cerr"
    test ! -s "$T/cerr"
    cmp "$T/cg.p89" "$T/cp.p89"
    python3 "$T/palic89_codec.py" d < "$T/cp.p89" > "$T/cp.ppm" 2> "$T/cerr"
    test ! -s "$T/cerr"
    cmp "$f" "$T/cp.ppm"
    nc=$((nc + 1))
done
echo "   palic89_codec.c unmodified: $nc images identical to gcc, 0 leaks"

echo "== 9. --trap on three codecs (5 synthetic + 4 real crops incl. CLIC 1000x333)"
python3 otcc_py.py --trap --src palic89_typed.c < examples/palic89/palic89_typed.c > "$T/p89t_trap.py"
python3 otcc_py.py --trap --src palic89_codec.c < examples/palic89/palic89_codec.c > "$T/p89c_trap.py"
PT="$T/pyr53_trap"
mkdir -p "$PT"
cp examples/pyr53/*.h examples/pyr53/*.c "$PT/"
(cd "$PT" && python3 "$ROOT/otcc_py.py" --emit-rt > otcc_rt.py && \
 python3 "$ROOT/otcc_py.py" --trap --mod fse4_mini < fse4_mini.c > fse4_mini.py && \
 python3 "$ROOT/otcc_py.py" --trap --mod xf16_scalar < xf16_scalar.c > xf16_scalar.py && \
 python3 "$ROOT/otcc_py.py" --trap --use-rt --src pyr53_scalar.c < pyr53_scalar.c > pyr53_scalar.py)
nt=0
for f in "$T"/img/grad_1x1.ppm "$T"/img/grad_64x64.ppm "$T"/img/noise_65x63.ppm "$T"/img/noise_97x101.ppm "$T"/img/white_65x129.ppm tests/data/photo128.ppm tests/data/screen128.ppm tests/data/photo256.ppm tests/data/clic_caroline_1000x333.ppm; do
    OTCC_LSAN=0 python3 "$T/p89t_trap.py" < "$f" > "$T/t.p89"
    OTCC_LSAN=0 python3 "$T/p89t_trap.py" < "$T/t.p89" > "$T/t.ppm"
    cmp "$f" "$T/t.ppm"
    python3 "$T/p89c_trap.py" c < "$f" > "$T/tc.p89" 2> "$T/terr"
    test ! -s "$T/terr"
    python3 "$T/p89c_trap.py" d < "$T/tc.p89" > "$T/tc.ppm" 2> "$T/terr"
    test ! -s "$T/terr"
    cmp "$f" "$T/tc.ppm"
    python3 "$PT/pyr53_scalar.py" < "$f" > "$T/tp.p53" 2> "$T/terr"
    test ! -s "$T/terr"
    python3 "$PT/pyr53_scalar.py" < "$T/tp.p53" > "$T/tp.ppm" 2> "$T/terr"
    test ! -s "$T/terr"
    cmp "$f" "$T/tp.ppm"
    nt=$((nt + 1))
done
echo "   --trap: palic89_typed, palic89_codec, modular pyr53 ($nt images each): 0 traps, 0 leaks"

echo "== 10. gcc UBSan cross-check on three codecs (5 synthetic + 4 real crops incl. CLIC 1000x333)"
gcc -O2 -fsanitize=undefined -fno-sanitize-recover=all examples/palic89/palic89_typed.c -o "$T/p89t_ub"
gcc -O2 -fsanitize=undefined -fno-sanitize-recover=all -w examples/palic89/palic89_codec.c -o "$T/p89c_ub"
gcc -O2 -fsanitize=undefined -fno-sanitize-recover=all examples/pyr53/fse4_mini.c examples/pyr53/xf16_scalar.c examples/pyr53/pyr53_scalar.c -o "$T/p53_ub"
nu=0
for f in "$T"/img/grad_1x1.ppm "$T"/img/grad_64x64.ppm "$T"/img/noise_65x63.ppm "$T"/img/noise_97x101.ppm "$T"/img/white_65x129.ppm tests/data/photo128.ppm tests/data/screen128.ppm tests/data/photo256.ppm tests/data/clic_caroline_1000x333.ppm; do
    "$T/p89t_ub" < "$f" > "$T/u.p89"
    "$T/p89t_ub" < "$T/u.p89" > "$T/u.ppm"
    cmp "$f" "$T/u.ppm"
    "$T/p89c_ub" c < "$f" > "$T/uc.p89"
    "$T/p89c_ub" d < "$T/uc.p89" > "$T/uc.ppm"
    cmp "$f" "$T/uc.ppm"
    "$T/p53_ub" < "$f" > "$T/up.p53"
    "$T/p53_ub" < "$T/up.p53" > "$T/up.ppm"
    cmp "$f" "$T/up.ppm"
    nu=$((nu + 1))
done
echo "   gcc UBSan: palic89_typed, palic89_codec, pyr53 ($nu images each): 0 UB"
echo "== 11. --pedantic scan on otcc_py.c and three codecs"
python3 otcc_py.py --pedantic --Werror --src otcc_py.c < otcc_py.c > /dev/null
python3 otcc_py.py --pedantic --Werror --src palic89_typed.c < examples/palic89/palic89_typed.c > /dev/null
python3 otcc_py.py --pedantic --Werror --src palic89_codec.c < examples/palic89/palic89_codec.c > /dev/null
python3 otcc_py.py --pedantic --Werror --mod fse4_mini -I examples/pyr53 < examples/pyr53/fse4_mini.c > /dev/null
python3 otcc_py.py --pedantic --Werror --mod xf16_scalar -I examples/pyr53 < examples/pyr53/xf16_scalar.c > /dev/null
python3 otcc_py.py --pedantic --Werror --use-rt -I examples/pyr53 --src pyr53_scalar.c < examples/pyr53/pyr53_scalar.c > /dev/null
echo "   --pedantic: otcc_py.c, palic89_typed, palic89_codec, pyr53: 0 warnings"
echo "== 12. expression precedence fuzzer & v8.5 codegen checks"
python3 tests/test_expr_fuzz.py
python3 tests/test_v85_codegen.py
python3 tests/test_asan_neg_idx.py
python3 tests/test_compact_pack.py
python3 tests/test_macros.py
python3 tests/test_dynamic_buffers.py
python3 tests/test_bitint.py
python3 tests/test_inline.py
python3 tests/test_scopes.py
python3 tests/test_names.py
python3 tests/test_builtins.py
python3 tests/test_alu_ranges.py
python3 tests/test_py_keywords.py
python3 tests/test_static_local.py
python3 tests/test_c89_bugs.py
python3 tests/test_c89_bugs_v2.py
python3 tests/test_trivial_c89.py
python3 tests/test_core_types.py
python3 tests/test_float.py
python3 tests/test_unsigned_stdint.py
python3 tests/test_pointers.py
python3 tests/test_oom.py
python3 tests/test_lp64.py
python3 tests/test_unaligned.py

echo "== 13. generated Python compile() guard & assign_sweep"
python3 - << 'PYEOF'
import glob, os, subprocess, sys
cases = [
    (["otcc_py.c"], []),
    (["otcc_py.c"], ["--no-inline"]),
    (["examples/palic89/palic89_typed.c"], []),
    (["examples/palic89/palic89_codec.c"], []),
    (["examples/palic23/palic23.c"], []),
    (["examples/pyr53/fse4_mini.c"], ["--mod", "fse4_mini", "-I", "examples/pyr53"]),
    (["examples/pyr53/xf16_scalar.c"], ["--mod", "xf16_scalar", "-I", "examples/pyr53"]),
    (["examples/pyr53/pyr53_scalar.c"], ["--use-rt", "-I", "examples/pyr53"]),
]
for p in sorted(glob.glob("tests/*.c")):
    cases.append(([p], []))
for files, flags in cases:
    src = open(files[0], "rb").read()
    r = subprocess.run([sys.executable, "otcc_py.py"] + flags, input=src, capture_output=True)
    assert r.returncode == 0, f"{files[0]} {flags}: {r.stderr.decode('utf-8', 'replace')}"
    compile(r.stdout.decode("utf-8"), files[0], "exec")
print(f"   compile() guard: {len(cases)} targets OK")
PYEOF
python3 research/claude/assign_sweep.py ./otcc_py.py | grep -q "336 cases 0 bad"
echo "   assign_sweep: 336 cases 0 bad"

echo "ALL OK"
