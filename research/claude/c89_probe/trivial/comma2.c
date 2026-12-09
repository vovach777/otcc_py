int k;
int f(){ k = k + 1; return k * 10; }
int g(int a){ return a + 1; }
int main(){ int a = 0, b = 5, r, i;
  r = (f(), f(), g((a = 3, a + 4)));
  for (i = 0, a = 0; i < 3 && (a += i, 1); i++, b--) ;
  if (b = 9, b > 8) r = r + 100;
  while (a++, a < 5) ;
  r = a ? (b++, b) : (b--, b);
  printf("%d %d %d %d %d\n", r, a, b, i, k); return 0; }
