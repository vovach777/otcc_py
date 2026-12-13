#!/usr/bin/env python3
"""M4 IOCCC comparison: otcc_py vs cpyast (own preprocessor) vs cpyast (gcc -E input).

Usage: ioccc_compare.py OTCC_PY CPYAST_PY WINNER_DIR OUT.tsv [--only 2006/sykes2,...] [--jobs N]

For every winner (same source pick as research/claude/ioccc_survey.py):
  ref    gcc -w -O0 -std=gnu89 (fallback gnu99) on the original source with the usual
         headers force-included, -lm; run with no args, stdin=/dev/null, 5 s, first 64 KiB of
         stdout.  Run twice: if the two outputs differ the entry is 'nondet' (time, rand, ...).
  otcc   strip #include, gcc -E -P -undef (as ioccc_survey.py), otcc_py -> .py, run.
  cpy    cpyast on the ORIGINAL source (its own preprocessor and built-in headers), -o .py, run.
  cpyE   cpyast on the same gcc -E text as otcc.
Python runs get 120 s and are compared on the same 64 KiB prefix: 'RUN==' when the prefix is
identical (and, if gcc finished on its own, the exit codes match too), 'RUN!=' otherwise.
--compile-only: no runs, COMPILED instead of RUN statuses; --run-timeout S (default 120).
Statuses per column: CERR (compile error), RUN==, RUN!=, RTIMEOUT (no output in time), and for
the ref column: ok / nondet / gcc-fail / no-output.
"""
import concurrent.futures as cf, os, re, subprocess, sys, glob, tempfile, collections

LIMIT = 65536
OPT = {'compile_only': False, 'run_timeout': 120}
HDRS = ['stdio.h', 'stdlib.h', 'string.h', 'math.h', 'ctype.h', 'time.h', 'unistd.h']


def pick_source(d):
    name = os.path.basename(d)
    for c in (os.path.join(d, 'prog.c'), os.path.join(d, name + '.c')):
        if os.path.exists(c):
            return c
    cs = [c for c in glob.glob(os.path.join(d, '*.c')) if '.orig' not in c and '.alt' not in c]
    return cs[0] if len(cs) == 1 else None


def bounded_run(cmd, timeout, env=None, cwd=None):
    """Run cmd (list), stdin=/dev/null, keep the first LIMIT bytes of stdout. -> (rc, out, timed_out)"""
    p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                         env=env, cwd=cwd, start_new_session=True)
    buf = bytearray()
    import threading
    def reader():
        while len(buf) < LIMIT:
            chunk = p.stdout.read1(65536) if hasattr(p.stdout, 'read1') else p.stdout.read(4096)
            if not chunk:
                break
            buf.extend(chunk)
    t = threading.Thread(target=reader, daemon=True)
    t.start()
    t.join(timeout)
    timed_out = t.is_alive() or p.poll() is None
    if len(buf) >= LIMIT or timed_out:
        try:
            os.killpg(p.pid, 9)
        except ProcessLookupError:
            pass
    try:
        rc = p.wait(5)
    except subprocess.TimeoutExpired:
        rc = None
    return rc, bytes(buf[:LIMIT]), timed_out or len(buf) >= LIMIT


def gcc_build(src, exe):
    inc = sum([['-include', h] for h in HDRS], [])
    for std in ('gnu89', 'gnu99'):
        r = subprocess.run(['gcc', '-w', '-O0', '-std=' + std, *inc, src, '-o', exe, '-lm'],
                           capture_output=True, text=True)
        if r.returncode == 0:
            return True
    return False


def first_err(stderr):
    lines = [l for l in stderr.splitlines() if 'error' in l.lower()]
    m = lines[0] if lines else (stderr.strip().splitlines() or [''])[-1]
    return re.sub(r'^\S+?:\d+(:\d+)?: ', '', m)[:110]


def compare(ref, got):
    rc_r, out_r, cut_r = ref
    rc_g, out_g, cut_g = got
    if not out_g and cut_g:
        return 'RTIMEOUT'
    n = len(out_r)
    if out_g[:n] != out_r:
        return 'RUN!='
    if not cut_r and len(out_g) != n:
        return 'RUN!='
    # exit status is compared only when gcc's is 0: falling off main() in gnu89 returns garbage
    if not cut_r and rc_r == 0 and rc_g != 0:
        return 'RUN!='
    return 'RUN=='


def one(args):
    d, root, otcc, cpy = args
    rel = d[len(root) + 1:]
    src = pick_source(d)
    if src is None:
        return None
    w = tempfile.mkdtemp(prefix='m4_')
    row = {'entry': rel}
    exe = os.path.join(w, 'ref')
    if not gcc_build(src, exe):
        row['ref'] = 'gcc-fail'
    elif OPT['compile_only']:
        row['ref'] = 'built'
    else:
        a = bounded_run([exe], 5, cwd=d)
        b = bounded_run([exe], 5, cwd=d)
        stamp = re.search(r'__(TIME|DATE|TIMESTAMP)__', open(src, encoding='latin-1').read())
        row['ref'] = 'nondet' if a[1] != b[1] or stamp else ('no-output' if not a[1] else 'ok')
        ref = a
    text = open(src, encoding='latin-1').read()
    body = ''.join(l for l in text.splitlines(True) if not re.match(r'\s*#\s*include', l))
    cppr = subprocess.run(['gcc', '-E', '-P', '-undef', '-w', '-x', 'c', '-'], input=body,
                          capture_output=True, text=True, encoding='latin-1')
    pp = os.path.join(w, 'pp.c')
    keep = ''.join(l for l in text.splitlines(True) if re.match(r'\s*#\s*include\s*<(stdint|inttypes)\.h>', l))
    if cppr.returncode == 0:  # otcc_py has <stdint.h>/<inttypes.h> built in (v8.26): put those lines back
        open(pp, 'w', encoding='latin-1').write(cppr.stdout)
        open(pp[:-2] + '_otcc.c', 'w', encoding='latin-1').write(keep + cppr.stdout)
    cpy_env = dict(os.environ, PYTHONPATH=os.path.dirname(os.path.abspath(cpy)))
    jobs = [('otcc', pp[:-2] + '_otcc.c' if cppr.returncode == 0 else None), ('cpy', src), ('cpyE', pp if cppr.returncode == 0 else None)]
    for col, inp in jobs:
        if inp is None:
            row[col], row[col + '_msg'] = 'CERR', 'cpp-fail'
            continue
        out_py = os.path.join(w, col + '.py')
        try:
            if col == 'otcc':
                r = subprocess.run([sys.executable, otcc, inp], capture_output=True, timeout=120, encoding='latin-1')
                ok = r.returncode == 0 and not [l for l in r.stderr.splitlines() if 'error' in l]
                if ok:
                    open(out_py, 'w', encoding='latin-1').write(r.stdout)
                env = dict(os.environ, OTCC_LSAN='0')
            else:
                r = subprocess.run([sys.executable, cpy, inp, '-o', out_py], capture_output=True, timeout=120,
                                   encoding='latin-1', stdin=subprocess.DEVNULL)
                ok = r.returncode == 0
                env = cpy_env
        except subprocess.TimeoutExpired:
            row[col], row[col + '_msg'] = 'CERR', 'compile timeout'
            continue
        if not ok:
            row[col], row[col + '_msg'] = 'CERR', first_err(r.stderr)
            continue
        if row['ref'] != 'ok' or OPT['compile_only']:
            row[col], row[col + '_msg'] = 'COMPILED', ''
            continue
        got = bounded_run([sys.executable, out_py], OPT['run_timeout'], env=env, cwd=d)
        row[col], row[col + '_msg'] = compare(ref, got), ''
    subprocess.run(['rm', '-rf', w])
    return row


def main():
    otcc, cpy, root, out = sys.argv[1:5]
    only = None
    jobs = 1
    if '--only' in sys.argv:
        only = set(sys.argv[sys.argv.index('--only') + 1].split(','))
    if '--jobs' in sys.argv:
        jobs = int(sys.argv[sys.argv.index('--jobs') + 1])
    OPT['compile_only'] = '--compile-only' in sys.argv
    if '--run-timeout' in sys.argv:
        OPT['run_timeout'] = float(sys.argv[sys.argv.index('--run-timeout') + 1])
    root = os.path.abspath(root)
    dirs = [d for d in sorted(glob.glob(os.path.join(root, '[12][0-9][0-9][0-9]', '*'))) if os.path.isdir(d)]
    if only:
        dirs = [d for d in dirs if d[len(root) + 1:] in only]
    with cf.ThreadPoolExecutor(jobs) as ex:
        rows = [r for r in ex.map(one, [(d, root, otcc, cpy) for d in dirs]) if r]
    cols = ['entry', 'ref', 'otcc', 'otcc_msg', 'cpy', 'cpy_msg', 'cpyE', 'cpyE_msg']
    with open(out, 'w') as f:
        f.write('\t'.join(cols) + '\n')
        for r in rows:
            f.write('\t'.join(str(r.get(c, '')) for c in cols) + '\n')
    print('entries', len(rows), ' ref:', dict(collections.Counter(r['ref'] for r in rows)))
    for col in ('otcc', 'cpy', 'cpyE'):
        c = collections.Counter(r[col] for r in rows)
        compiled = sum(v for k, v in c.items() if k != 'CERR')
        print('%-5s compiled %3d  RUN== %3d  RUN!= %3d  RTIMEOUT %3d  (CERR %d)' % (
            col, compiled, c['RUN=='], c['RUN!='], c['RTIMEOUT'], c['CERR']))
    for col in ('otcc', 'cpy', 'cpyE'):
        errs = collections.Counter(re.sub(r"'[^']*'", "'X'", r[col + '_msg']) for r in rows if r[col] == 'CERR')
        print('\nTop compile errors, %s:' % col)
        for k, v in errs.most_common(8):
            print('  %3d %s' % (v, k))


if __name__ == '__main__':
    main()
