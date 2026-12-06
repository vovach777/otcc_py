#!/bin/sh
# Full check of otcc_py: self-hosting fixpoint, tests against gcc, ASan/LSan tests,
# palic89 round-trip against its gcc build on synthetic images.
# Needs: gcc, python3 (3.8+). Run from the repository root:  sh check.sh
set -e
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

echo "== 1. self-hosting fixpoint"
gcc -O2 -Wall -Wextra otcc_py.c -o "$T/stage0"
"$T/stage0" < otcc_py.c > "$T/s1.py"
python3 "$T/s1.py" < otcc_py.c > "$T/s2.py"
cmp "$T/s1.py" "$T/s2.py"
cmp "$T/s1.py" stage1.py
echo "   stage0 -> s1.py -> s2.py identical, s1.py == stage1.py"

echo "== 2. tests: output of the Python build == gcc build"
for t in test_semantics test_types test_pp_intrinsics; do
    gcc -O2 -fno-strict-aliasing -w "tests/$t.c" -o "$T/$t"
    "$T/$t" < /dev/null > "$T/$t.gcc"
    python3 stage1.py < "tests/$t.c" > "$T/$t.py"
    OTCC_LSAN=0 python3 "$T/$t.py" < /dev/null | grep -v '^dialect=' > "$T/$t.out"
    cmp "$T/$t.gcc" "$T/$t.out"
    echo "   $t ok"
done

echo "== 3. ASan/LSan"
python3 tests/test_asan.py

echo "== 4. palic89: Python stream == gcc stream, round-trip"
gcc -std=c89 -pedantic -Wall -Wextra -O2 examples/palic89/palic89_typed.c -o "$T/palic89"
python3 stage1.py < examples/palic89/palic89_typed.c > "$T/palic89.py"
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
echo "ALL OK"
