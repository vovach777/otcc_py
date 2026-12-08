int main(){ int n = 0, k = 5, s = 0, i = 0;
  do { n += k; } while (--k);
  do n++; while (0);
  do { i++; if (i == 2) continue; if (i == 5) break; s += i; } while (i < 10);
  printf("%d %d %d\n", n, s, i); return 0; }
