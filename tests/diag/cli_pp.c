#ifndef N
#define N 7
#endif
#ifdef FLAG
int flag = 1;
#else
int flag = 0;
#endif
int main() { printf("%d %d\n", N, flag); return 0; }
