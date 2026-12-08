int main(){ int *a = malloc(8 * sizeof(int)); int *p; int s = 0; int i; for (i = 0; i < 8; i++) a[i] = i * i;
  p = a; while (p - a < 8) { s = s + *p; p++; } p -= 8; p += 2;
  printf("%d %d %d\n", s, *p, (int)(p - a)); free(a); return 0; }
