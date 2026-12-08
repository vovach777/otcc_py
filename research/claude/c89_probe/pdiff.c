int main(){ int a[10]; int *p = a; int *q = a + 7; int *r; int i; for (i = 0; i < 10; i++) a[i] = i;
  p += 3; q--; r = q - 2; p++;
  printf("%d %d %d %d %d\n", (int)(q - p), (int)(p - a), (int)(a - a), *r, (int)(r - p));
  return 0; }
