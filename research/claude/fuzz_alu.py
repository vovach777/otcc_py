#!/usr/bin/env python3
"""Differential fuzzer: otcc_py vs clang (C23) for the (sign,N) ALU, interval
analysis, SSA/return ranges and lazy unsigned masks.  UB lines are filtered
with clang -fsanitize=undefined (line-based).  Usage: fuzz_alu.py OTCC_PY SEED COUNT"""
import random, subprocess, sys, os, tempfile, re

T = {  # name: (ctype, bits, signed, kind)  kind: 'std' promotes, 'bi' = _BitInt
 'uc':  ('unsigned char', 8, 0, 'std'), 'sc': ('char', 8, 1, 'std'),
 'sh':  ('short', 16, 1, 'std'), 'us': ('unsigned short', 16, 0, 'std'),
 'in':  ('int', 32, 1, 'std'),
 'u5':  ('unsigned _BitInt(5)', 5, 0, 'bi'), 'u8': ('unsigned _BitInt(8)', 8, 0, 'bi'),
 'u12': ('unsigned _BitInt(12)', 12, 0, 'bi'), 'u30': ('unsigned _BitInt(30)', 30, 0, 'bi'),
 'u32': ('unsigned _BitInt(32)', 32, 0, 'bi'), 'u64': ('unsigned _BitInt(64)', 64, 0, 'bi'),
 's12': ('_BitInt(12)', 12, 1, 'bi'), 's7': ('_BitInt(7)', 7, 1, 'bi'),
}
SCAL = [t for t in T if t not in ('uc', 'us')]   # unsigned char/short scalars: stage B
CASTS = list(T)
MEM = ['uc', 'sc', 'sh', 'us', 'in', 'u5', 'u12', 's12', 'u30', 'u64']

def rval(t):
    c, b, s, k = T[t]
    if s: return random.randint(-(1 << (b - 1)), (1 << (b - 1)) - 1)
    return random.randint(0, (1 << b) - 1)

def lit(v, t):
    c = T[t][0]
    if T[t][1] == 64 and not T[t][2]:
        return '((%s)%du << 32 | (%s)%du)' % (c, v >> 32, c, v & 0xFFFFFFFF)
    if v < 0: return '(%s)(%d)' % (c, v)
    return '(%s)%d' % (c, v) if v > 2147483647 or t != 'in' else str(v)

def gexpr(vars_, d):
    r = random.random()
    if d <= 0 or r < 0.25:
        if random.random() < 0.7: return random.choice(vars_)
        return str(random.choice([0, 1, 2, 3, 7, 15, 31, 100, 127, 128, 255, 256, 511, 1000, 1280, 4095, 65535]))
    op = random.choice(['+', '-', '*', '&', '|', '^', '<<', '>>', '/', '%', '~', 'neg', '?:', 'cmp', 'cast', '&K', '!', '&&'])
    a = gexpr(vars_, d - 1)
    if op == '~': return '(~%s)' % a
    if op == 'neg': return '(-%s)' % a
    if op == '!': return '(!%s)' % a
    if op == 'cast': return '((%s)%s)' % (T[random.choice(CASTS)][0], a)
    if op == '&K': return '(%s & %d)' % (a, random.choice([1, 7, 255, 511, 1023, 65535]))
    if op in ('<<', '>>'): return '(%s %s %d)' % (a, op, random.randint(0, 4))
    if op in ('/', '%'): return '(%s %s %d)' % (a, op, random.choice([1, 2, 3, 7, 16, 255]))
    b = gexpr(vars_, d - 1)
    if op == '?:': return '(%s ? %s : %s)' % (gexpr(vars_, d - 1), a, b)
    if op == 'cmp': return '(%s %s %s)' % (a, random.choice(['<', '<=', '==', '!=', '>', '>=']), b)
    return '(%s %s %s)' % (a, op, b)

def pr(dst, t):
    c, b, s, k = T[t]
    if b == 64: return 'printf("%%u %%u\\n", (unsigned)(%s >> 32), (unsigned)(%s));' % (dst, dst)
    if b == 32 and not s: return 'printf("%%u\\n", (unsigned)(%s));' % dst
    return 'printf("%%d\\n", (int)(%s));' % dst

def gen(seed):
    random.seed(seed)
    L = []
    for t in MEM: L.append('%s m_%s[4];' % (T[t][0], t))
    # helper functions: return ranges + SSA locals
    fns = []
    for k in range(4):
        pt = random.choice(['sc', 'sh', 'u8', 'u12', 's7'])
        rt = random.choice(['in', 'sh', 'sc', 'u12', 'u30'])
        e1 = gexpr(['p'], 2)
        L.append('%s f%d(%s p){ int t; t = %s; if (p > 3) return t & 255; return %s; }' % (T[rt][0], k, T[pt][0], e1, gexpr(['p', 't'], 2)))
        fns.append((k, pt))
    params = ['p_' + t for t in SCAL]
    L.append('int run(%s) {' % ', '.join('%s p_%s' % (T[t][0], t) for t in SCAL))
    ssa = []
    for k in range(6):
        t = random.choice(SCAL)
        L.append('  %s q%d;' % (T[t][0], k))
        ssa.append(('q%d' % k, t))
    body = []
    vars_ = list(params)
    for name, t in ssa:
        body.append('  %s = %s; %s' % (name, gexpr(vars_, 3), pr(name, t)))
        vars_.append(name)
    for k in range(len(fns)):
        vars_.append('f%d(%s)' % (k, random.choice(params)))
    for n in range(70):
        e = gexpr(vars_, random.randint(1, 4))
        if random.random() < 0.5:
            t = random.choice(MEM); dst = 'm_%s[%d]' % (t, random.randint(0, 3))
        else:
            t = random.choice(SCAL); dst = 'v%d' % n
            L.append('  %s v%d;' % (T[t][0], n))
        body.append('  %s = %s; %s' % (dst, e, pr(dst, t)))
    L += body
    L.append('  return 0; }')
    args = [lit(rval(t), t) for t in SCAL]
    L.append('int main(){ return run(%s); }' % ', '.join(args))
    return '\n'.join(L) + '\n'

def clang_run(src, d):
    cf = os.path.join(d, 'c.c'); open(cf, 'w').write(src)
    cl = subprocess.run(['clang', '-std=c2x', '-w', '-include', 'stdio.h', '-fsanitize=undefined',
                         '-fsanitize-trap=undefined', '-o', d + '/a', cf], capture_output=True)
    if cl.returncode: raise RuntimeError(cl.stderr.decode()[:400])
    r = subprocess.run([d + '/a'], capture_output=True, text=True)
    return r.returncode, r.stdout.splitlines()

MODES = [m.split() for m in os.environ.get('FUZZ_MODES', '|--no-inline').split('|')]

def main():
    otcc, seed0, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    d = tempfile.mkdtemp()
    bad = tot = skipped = 0
    for s in range(seed0, seed0 + count):
        srcl = gen(s).splitlines()
        pass
        srcl[-1] = srcl[-1].replace('int main(){', 'int main(){\n#ifndef __OTCC_PY__\n setvbuf(stdout, 0, 2, 0);\n#endif\n')
        plines = [i for i, l in enumerate(srcl) if l.startswith('  ') and 'printf' in l]
        for it in range(80):
            rc, out = clang_run('\n'.join(srcl) + '\n', d)
            if rc == 0: break
            k = len(out)                      # statement k trapped
            if k >= len(plines): raise RuntimeError('trap outside body seed %d' % s)
            i = plines[k]
            dst = srcl[i].split(' = ', 1)[0].strip()
            srcl[i] = '  %s = 0; %s' % (dst, srcl[i].split('; ', 1)[1] if '; ' in srcl[i] else '')
            skipped += 1
        else:
            print('too many UB', s); continue
        src = '\n'.join(srcl) + '\n'
        cf = os.path.join(d, 'f.c'); open(cf, 'w').write(src)
        for mode in MODES:
            py = subprocess.run(['python3', otcc] + mode + [cf], capture_output=True, text=True)
            if py.returncode: print('otcc fail', s, mode, py.stderr[:300]); bad += 1; continue
            pf = os.path.join(d, 'f.py'); open(pf, 'w').write(py.stdout)
            o = subprocess.run(['python3', pf], capture_output=True, text=True, input='')
            lo = o.stdout.splitlines()
            if len(lo) != len(out):
                print('length mismatch', s, mode, len(lo), len(out), o.stderr[-300:]); bad += 1; continue
            for i, a, b in zip(plines, out, lo):
                tot += 1
                if a != b:
                    bad += 1
                    print('DIFF seed=%d mode=%s clang=%s otcc=%s\n   %s' % (s, mode, a, b, srcl[i][:400]))
                    break
    print('checked', tot, 'bad', bad, 'ub-skipped', skipped)
main()
