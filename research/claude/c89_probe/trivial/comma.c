int f(int a, int b){ return a * 10 + b; }
int main(){ int a = 0, b = 0, c, i, j, s = 0, x;
  a = 1, b = 2;
  for (i = 0, j = 10; i < j; i++, j--) s += i * j;
  x = (a++, b += 3, a + b);
  c = a > 1 ? b = 7, b + 1 : 0, s = s + 1;
  printf("%d %d %d %d %d %d %d\n", a, b, c, s, x, f((a, b), 4), i);
  i = 0; while (c = i * 2, i++ < 3) s += c;
  printf("%d %d\n", s, c); return 0; }
