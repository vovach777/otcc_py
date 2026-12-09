#!/usr/bin/env python3
"""M4 metric 2/4: palic89_typed encode/decode speed and compile speed, otcc_py vs cpyast.
Usage: bench_palic.py OTCC_PY CPYAST_PY PALIC89_TYPED_C IMG.ppm [runs=7]
CPU time (user+sys of the child) per run, runs interleaved otcc/cpyast, median of N.
Checks: both streams byte-identical to each other, decode == original image."""
import os, resource, statistics, subprocess, sys, tempfile
otcc, cpy, src, img = sys.argv[1:5]
runs = int(sys.argv[5]) if len(sys.argv) > 5 else 7
w = tempfile.mkdtemp()
def cpu(cmd, stdin=None, stdout=None, env=None):
    b = resource.getrusage(resource.RUSAGE_CHILDREN)
    subprocess.run(cmd, stdin=stdin, stdout=stdout, stderr=subprocess.DEVNULL, check=True, env=env)
    a = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (a.ru_utime - b.ru_utime) + (a.ru_stime - b.ru_stime)
o_py, c_py = os.path.join(w, 'o.py'), os.path.join(w, 'c.py')
env_o = dict(os.environ, OTCC_LSAN='0')
env_c = dict(os.environ, PYTHONPATH=os.path.dirname(os.path.abspath(cpy)))
t = {'otcc compile': [], 'cpyast compile': [], 'otcc enc': [], 'cpyast enc': [], 'otcc dec': [], 'cpyast dec': []}
for i in range(runs):
    with open(src) as f, open(o_py, 'w') as g: t['otcc compile'].append(cpu([sys.executable, otcc], stdin=f, stdout=g))
    t['cpyast compile'].append(cpu([sys.executable, cpy, src, '-o', c_py], stdin=subprocess.DEVNULL))
    for name, py, env in (('otcc', o_py, env_o), ('cpyast', c_py, env_c)):
        enc = os.path.join(w, name + '.p89'); dec = os.path.join(w, name + '.ppm')
        with open(img, 'rb') as f, open(enc, 'wb') as g: t[name + ' enc'].append(cpu([sys.executable, py], stdin=f, stdout=g, env=env))
        with open(enc, 'rb') as f, open(dec, 'wb') as g: t[name + ' dec'].append(cpu([sys.executable, py], stdin=f, stdout=g, env=env))
same = open(os.path.join(w, 'otcc.p89'), 'rb').read() == open(os.path.join(w, 'cpyast.p89'), 'rb').read()
rt = all(open(os.path.join(w, n + '.ppm'), 'rb').read() == open(img, 'rb').read() for n in ('otcc', 'cpyast'))
print('streams identical: %s, round-trip exact: %s, stream %d bytes' % (same, rt, os.path.getsize(os.path.join(w, 'otcc.p89'))))
for k, v in t.items():
    print('%-15s median %.3f s  (min %.3f, max %.3f, n=%d)' % (k, statistics.median(v), min(v), max(v), len(v)))
for op in ('compile', 'enc', 'dec'):
    print('cpyast/otcc %-8s %.2fx' % (op, statistics.median(t['cpyast ' + op]) / statistics.median(t['otcc ' + op])))
