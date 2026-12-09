#!/usr/bin/env python3
"""Sweep assignment-as-expression: types x compound operators x contexts (store, arg, cond, chain, comma, ?:),
gcc vs otcc_py. Usage: assign_sweep.py OTCC_PY   (prints failing cases; 0 bad expected)."""
import subprocess, itertools, sys
otcc=sys.argv[1]
types=['unsigned','unsigned char','unsigned short','unsigned long','int','char','short']
ops=['=','+=','*=','<<=','|=','/=']
ctx={'store':'h[i] = (V {op} E);','store_np':'h[i] = V {op} E;','store8_np':'m[i] = V {op} E;','arg':'g = id(V {op} E);','cond':'if ((V {op} E) > 3u) g = 1;','chain':'W = V {op} E;','comma':'g = (V {op} E, V);','tern':'g = i ? V {op} E : 0u;'}
bad=[];n=0
for t,op,(cn,cx) in itertools.product(types,ops,ctx.items()):
    body=cx.replace('{op}',op)
    src=f'''unsigned h[4]; unsigned char m[4]; unsigned g;
unsigned id(unsigned v){{ return v; }}
int main(void){{ {t} V = 100; unsigned W = 0; int i = 1; unsigned E0 = 3000000000u;
#define E (E0 % 7u + 1u)
 {body}
 printf("%u %u %u %u %u\\n", (unsigned)V, W, g, h[1], m[1]); return 0; }}
'''
    n+=1
    open('t.c','w').write('#include <stdio.h>\n'+src); open('o.c','w').write(src)
    subprocess.run(['gcc','-w','t.c','-o','t'],check=True)
    ref=subprocess.run(['./t'],capture_output=True,text=True).stdout
    p=subprocess.run(['python3',otcc,'o.c'],capture_output=True,text=True)
    if p.returncode: bad.append((t,op,cn,'CERR '+p.stderr.strip()[:80])); continue
    open('o.py','w').write(p.stdout)
    q=subprocess.run(['python3','o.py'],capture_output=True,text=True)
    if q.stdout!=ref: bad.append((t,op,cn,((q.stderr.strip().splitlines() or ['wrong'])[-1][:60])+' | gcc '+ref.strip()+' | py '+q.stdout.strip()))
print(n,'cases',len(bad),'bad')
from collections import Counter
print(Counter((b[0],b[1]) for b in bad).most_common(40))
print(Counter(b[2] for b in bad))
for b in bad[:6]: print(b)
