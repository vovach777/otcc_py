#!/usr/bin/env python3
"""M4 metric 1: run the cpyast regression suite's run-cases through otcc_py too.
Usage: suite_cross.py OTCC_PY SUITE_TESTS_DIR      (SUITE_TESTS_DIR = compiler/tests of cpyast)
Each case's C file: #include lines stripped, gcc -E -P -undef (as ioccc_survey.py), otcc_py, run
with the case's args/stdin; stdout compared with the case's gcc .out.  Prints a table and totals:
otcc_py OK / WRONG / CERR / RERR on the cases cpyast passes."""
import json, os, re, subprocess, sys, tempfile
otcc, tests = sys.argv[1], os.path.abspath(sys.argv[2])
cases = [c for c in json.load(open(os.path.join(tests, 'cases.json'))) if 'expect_out' in c]
tot = {}
w = tempfile.mkdtemp()
for c in cases:
    text = open(os.path.join(tests, c['src']), encoding='latin-1').read()
    body = ''.join(l for l in text.splitlines(True) if not re.match(r'\s*#\s*include', l))
    pp = subprocess.run(['gcc', '-E', '-P', '-undef', '-w', '-x', 'c', '-'], input=body, capture_output=True, text=True)
    r = subprocess.run([sys.executable, otcc, '/dev/stdin'], input=pp.stdout, capture_output=True, text=True)
    if r.returncode or 'error' in r.stderr:
        st = 'CERR'
    else:
        py = os.path.join(w, 'o.py'); open(py, 'w').write(r.stdout)
        inp = open(os.path.join(tests, c['stdin']), 'rb').read() if c.get('stdin') else b''
        try:
            q = subprocess.run([sys.executable, py, *c['args']], input=inp, capture_output=True, timeout=120,
                               env=dict(os.environ, OTCC_LSAN='0'))
            exp = open(os.path.join(tests, c['expect_out']), 'rb').read()
            st = 'OK' if q.stdout == exp and q.returncode == c['expect_rc'] else ('RERR' if q.returncode and not q.stdout else 'WRONG')
        except subprocess.TimeoutExpired:
            st = 'TIMEOUT'
    tot[st] = tot.get(st, 0) + 1
    print('%-8s %s' % (st, c['name']))
print('otcc_py on cpyast suite run-cases (%d):' % len(cases), tot)
