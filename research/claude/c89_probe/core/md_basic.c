char m[50][9];
int t3[2][3][4];
int g2[3][2] = {{1, 2}, {3, 4}, {5, 6}};
int sum(int a[][3], int n){ int i, j, s = 0; for (i = 0; i < n; i++) for (j = 0; j < 3; j++) s += a[i][j]; return s; }
int rows(int (*p)[3]){ return p[1][2] + (*p)[0]; }
int main(){ int a[4][3]; int i, j, k; int (*p)[3]; int *q;
  for (i = 0; i < 4; i++) for (j = 0; j < 3; j++) a[i][j] = i * 10 + j;
  for (i = 0; i < 2; i++) for (j = 0; j < 3; j++) for (k = 0; k < 4; k++) t3[i][j][k] = i * 100 + j * 10 + k;
  m[3][0] = 'r'; m[3][1] = 'o'; m[3][2] = 'w'; m[3][3] = 0; m[4][0] = 'x';
  p = a + 1; q = a[2];
  printf("%d %d %d %d\n", sum(a, 4), rows(a), p[0][1], q[2]);
  printf("%d %d %d %d\n", (int)sizeof(a), (int)sizeof(a[0]), (int)sizeof(t3[1]), (int)sizeof(m));
  printf("%s %c %d %d %d\n", m[3], m[4][0], t3[1][2][3], *(*(a + 3) + 1), g2[2][1]);
  printf("%d %d %d\n", (int)(&a[3][0] - &a[0][0]), (int)(p - a), (int)(&t3[1][0][0] - &t3[0][0][0]));
  return 0; }
