#include <stdio.h>
int depth(int n){ static int calls; calls = calls + 1; if (n > 0) return depth(n - 1); return calls; }
char *name(){ static char buf[8]; buf[0] = 'o'; buf[1] = 'k'; buf[2] = 0; return buf; }
int *slot(){ static int v = 7; return &v; }
static inline int inc(int d){ static int acc = 1000; acc = acc + d; return acc; }
int twice(){ int r; r = inc(1); r = inc(2); return r; }
int loop(){ int i = 0; int s = 0; while (i < 3) { static int z = 5; z = z + 1; s = s + z; i = i + 1; } return s; }
unsigned _BitInt(32) h(){ static unsigned _BitInt(32) x = 4000000000u; x = x + 500000000u; return x; }
int main(){ int *p; printf("%d\n", depth(4)); printf("%d\n", depth(2)); printf("%s\n", name());
  p = slot(); *p = *p + 1; printf("%d %d\n", *slot(), *p);
  { int a1 = twice(); int a2 = inc(0); int a3 = twice(); printf("%d %d %d\n", a1, a2, a3); }
  { int l1 = loop(); int l2 = loop(); printf("%d %d\n", l1, l2); }
  { unsigned _BitInt(32) h1 = h(); unsigned _BitInt(32) h2 = h(); printf("%u %u\n", (unsigned)h1, (unsigned)h2); }
  return 0; }
