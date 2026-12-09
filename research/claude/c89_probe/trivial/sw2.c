int classify(int c){ int r = 0;
  switch (c) { case 'a': case 'e': case 'i': r = 1; break; case ' ': r = 2; break; default: if (c >= '0' && c <= '9') { r = 3; break; } r = 4; }
  return r; }
int main(){ int i, s = 0, n = 0; char *t = "ai 7x!";
  for (i = 0; t[i]; i++) s = s * 5 + classify(t[i]);
  i = 0;
  while (i < 10) { switch (i % 3) { case 0: i += 2; continue; case 1: n++; default: n += 10; } i++; }
  switch (n) { case 1: n = -1; }
  { int x = 2; switch (x) { case 2: { int y = 5; switch (y) { case 5: n += 1000; break; } } case 3: n += 1; } }
  printf("%d %d %d\n", s, n, i); return 0; }
