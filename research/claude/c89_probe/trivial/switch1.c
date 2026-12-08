int nm(int k){ switch (k) { case 0: return 10; case 1: case 2: return 20; default: return 30; } }
int main(){ int s = 0, i, k = 0;
  for (i = 0; i < 6; i++) switch (i) { case 0: s += 1; case 1: s += 10; break; case 3: continue; default: s += 100; }
  switch (3) { default: k = 1; case 1: k += 2; }
  switch (i) { }
  switch ('b') { case 'a': k += 100; break; case 'b': k += 1000; }
  printf("%d %d %d %d %d\n", s, nm(0), nm(2), nm(9), k); return 0; }
