int main(){ int i = 0, j, s = 0;
  do { j = 0; do { if (j == 1) { j++; continue; } s += i * 10 + j; j++; } while (j < 3); i++; if (i == 3) continue; s += 1000; } while (i < 4);
  printf("%d %d %d\n", s, i, j); return 0; }
