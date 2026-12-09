#!/usr/bin/env python3
"""Survey IOCCC winners for otcc_py: strip #include, run cpp -E -P (expands all macros),
compile with otcc_py, classify the first error. Usage: ioccc_survey.py OTCC_PY WINNER_DIR OUT.tsv

#include <stdint.h> / <inttypes.h> are put back in front of the cpp output (otcc_py has them built in,
v8.26). OK means otcc_py exits 0 AND the generated Python compiles; otherwise PYERR with the SyntaxError."""
import os, re, subprocess, sys, glob, collections
otcc, root, out = sys.argv[1:4]
rows = []
for d in sorted(glob.glob(os.path.join(root, '[12][0-9][0-9][0-9]', '*'))):
    if not os.path.isdir(d): continue
    name = os.path.basename(d)
    cands = [os.path.join(d, 'prog.c'), os.path.join(d, name + '.c')]
    src = next((c for c in cands if os.path.exists(c)), None)
    if src is None:
        cs = [c for c in glob.glob(os.path.join(d, '*.c')) if '.orig' not in c and '.alt' not in c]
        if len(cs) != 1: continue
        src = cs[0]
    text = open(src, encoding='latin-1').read()
    flt = bool(re.search(r'\b(float|double)\b|\b\d+\.\d*|\be[+-]?\d', text)) and bool(re.search(r'\b(float|double)\b', text))
    body = ''.join(l for l in text.splitlines(True) if not re.match(r'\s*#\s*include', l))
    cpp = subprocess.run(['gcc', '-E', '-P', '-undef', '-w', '-x', 'c', '-'], input=body, capture_output=True, text=True, encoding='latin-1')
    if cpp.returncode:
        rows.append((d[len(root)+1:], len(text), flt, 'cpp-fail', cpp.stderr.strip().splitlines()[0][:100] if cpp.stderr else '')); continue
    keep = ''.join(l for l in text.splitlines(True) if re.match(r'\s*#\s*include\s*<(stdint|inttypes)\.h>', l))
    pp = keep + cpp.stdout
    open('/tmp/ioc_s.c', 'w', encoding='latin-1').write(pp)
    try:
        r = subprocess.run(['python3', otcc, '/tmp/ioc_s.c'], capture_output=True, text=True, timeout=60, encoding='latin-1')
        err = [l for l in r.stderr.splitlines() if 'error' in l]
        if r.returncode == 0 and not err:
            try:
                compile(r.stdout, 'gen.py', 'exec')
                status, msg = 'OK', ''
            except SyntaxError as e:
                status, msg = 'PYERR', ('line %s: %s' % (e.lineno, e.msg))[:110]
        else:
            m = err[0] if err else r.stderr.strip()[:120]
            msg = re.sub(r'^/tmp/ioc_s\.c:\d+: ', '', m)[:110]
            status = 'ERR'
    except subprocess.TimeoutExpired:
        status, msg = 'timeout', ''
    rows.append((d[len(root)+1:], len(text), flt, status, msg))
with open(out, 'w') as f:
    for r in rows: f.write('\t'.join(map(str, r)) + '\n')
cat = collections.Counter()
for r in rows:
    if r[3] not in ('ERR', 'PYERR'): cat[r[3]] += 1; continue
    m = r[4]
    m = (r[3] + ' ' if r[3] == 'PYERR' else '') + re.sub(r"'[^']*'", "'X'", m)
    cat[m] += 1
print('entries', len(rows))
for k, v in cat.most_common(25): print(v, k)
