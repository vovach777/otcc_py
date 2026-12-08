#include <stdio.h>
int cnt(){ static int n = 10; n = n + 1; return n; }
int cnt2(){ static int k; k = k + 1; return k; }
int fib_memo(int i){ static int memo[32]; static int ready; int j;
    if (!ready) { memo[0] = 0; memo[1] = 1; j = 2; while (j < 32) { memo[j] = memo[j-1] + memo[j-2]; j = j + 1; } ready = 1; }
    return memo[i]; }
static inline int tick(){ static int t; t = t + 1; return t; }
int a(){ static int x = 100; x = x + 1; return x; }
int b(){ static int x = 200; x = x + 1; return x; }
int main(){ int i = 0; cnt(); cnt(); cnt2(); cnt2();
    printf("%d %d\n", cnt(), cnt2());
    printf("%d %d\n", fib_memo(10), fib_memo(20));
    while (i < 3) { tick(); i = i + 1; } printf("%d\n", tick());
    a(); b(); printf("%d %d\n", a(), b());
    return 0; }
