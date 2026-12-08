add(a, b) int a, b; { return a + b; }
mul(a, b) { return a * b; }
int sum(v, n) int v[]; int n; { int i, s = 0; for (i = 0; i < n; i++) s += v[i]; return s; }
M = 4, N;
main(){ int v[3]; v[0] = 1; v[1] = 2; v[2] = 3; N = 5; printf("%d %d %d %d\n", add(2, 3), mul(M, N), sum(v, 3), M); return 0; }
