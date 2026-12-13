#!/usr/bin/env python3
"""IOCCC test base for the compilers + libc survey.

Usage: ioccc_base.py WINNER_DIR COMPARE.tsv OUTDIR   (COMPARE.tsv from ioccc_compare.py --compile-only)
Base = winners gcc builds with the usual headers, minus setjmp/longjmp and system-specific
headers (X11, curses, termios, sockets, ...). Writes OUTDIR/base.txt and OUTDIR/use.json
(libc symbol -> entries, from nm -u of the gcc object).
"""
import csv, glob, os, re, subprocess, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ioccc_compare import pick_source, HDRS
root, tsv, outd = sys.argv[1:4]
os.makedirs(outd, exist_ok=True)
rows = {r['entry']: r for r in csv.DictReader(open(tsv), delimiter='\t')}
EXCL_HDR = re.compile(r'#\s*include\s*<(X11/|curses|ncurses|setjmp|termios|termio|sgtty|sys/socket|netinet|netdb|arpa/|GL/|SDL)', re.I)
base, excl = [], collections.Counter()
use = collections.defaultdict(set)
inc = sum([['-include', h] for h in HDRS], [])
for d in sorted(glob.glob(os.path.join(root, '[12][0-9][0-9][0-9]', '*'))):
    rel = d[len(root)+1:]
    if rel not in rows: continue
    src = pick_source(d)
    t = open(src, encoding='latin-1').read()
    if rows[rel]['ref'] == 'gcc-fail': excl['gcc-fail (old systems/flags)'] += 1; continue
    m = EXCL_HDR.search(t)
    if m or re.search(r'\b(setjmp|longjmp)\b', t): excl['hdr ' + (m.group(1) if m else 'setjmp')] += 1; continue
    base.append(rel)
    o = os.path.join(outd, 'o.o')
    fl = rows[rel].get('flags', '').split()      # -D/-U/-I of the entry's Makefile
    for extra in ([], inc):
        for std in ('gnu89', 'gnu99'):
            r = subprocess.run(['gcc', '-w', '-c', '-O0', '-std=' + std, *fl, *extra, src, '-o', o],
                               capture_output=True, cwd=d)
            if r.returncode == 0: break
        if r.returncode == 0: break
    syms = subprocess.run(['nm', '-u', o], capture_output=True, text=True).stdout.split()
    for s in syms:
        if s not in ('U',): use[s].add(rel)
open(os.path.join(outd, 'base.txt'), 'w').write('\n'.join(base) + '\n')
print('base', len(base), 'excluded', dict(excl))
import json
json.dump({k: sorted(v) for k, v in use.items()}, open(os.path.join(outd, 'use.json'), 'w'))
