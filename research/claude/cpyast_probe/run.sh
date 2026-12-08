#!/bin/sh
# Probe Grok's cpyast (C99 -> Python ast). Usage: run.sh /path/to/cpyast.py
C="python3 $1 --run"; cd "$(dirname "$0")"
$C ring_probe.c </dev/null | cmp - ring_probe.expected && echo "ring_probe OK"
for f in *.c; do [ $f = ring_probe.c ] && continue; printf '%s: ' $f; $C $f -- a bb </dev/null 2>&1 | head -2 | tr '\n' '|'; echo; done
