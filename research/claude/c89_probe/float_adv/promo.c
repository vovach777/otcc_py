int main(){ float f = 0.1f; double d; int i = 16777217; float g; double h; char c; short s; float a[3]; double sum = 0; int k;
  d = f + 0.1; printf("1 %.17g %.9g %.17g\n", d, f + 1, (double)(f * 3));
  printf("2 %.9g %.9g\n", (float)i, (float)2147483647);
  g = f * f * f; h = (double)f * f * f; printf("3 %.17g %.17g\n", (double)g, h);
  printf("4 %d %d %d\n", (int)1e9f, (int)-1e-9, (int)3.99);
  c = 65.7; s = -3.9; printf("5 %d %d\n", c, s);
  a[0] = 1.5f; a[1] = 2.25f; a[2] = 0; for (k = 0; k < 3; k++) sum += a[k]; printf("6 %g %d\n", sum, (int)sizeof(a));
  return 0; }
