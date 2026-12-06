#include <stdio.h>
#include <stdlib.h>

#ifndef __OTCC_PY__
int __bitwidth(int x) {
    return x ? (32 - __builtin_clz((unsigned int)x)) : 0;
}
#endif

#define MY_FLAG
#define MY_VAL 42
#define NEG_VAL -7

int main() {
    int dialect = 0;
    int ver = 0;
    int ge4 = 0;
    int ge99 = 0;

#ifdef __OTCC_PY__
    dialect = __OTCC_PY__;
    ver = __OTCC_PY_VERSION__;
#if __OTCC_PY__ >= 4
    ge4 = 1;
#else
    ge4 = 999;
#endif
#if __OTCC_PY__ >= 99
    ge99 = 1;
#endif
#else
    dialect = 0;
    ver = 0;
    ge4 = 1;
    ge99 = 0;
#endif

    int f1 = 0;
#ifdef MY_FLAG
    f1 = MY_VAL;
#endif
#undef MY_FLAG
    int f2 = 0;
#ifdef MY_FLAG
    f2 = 1;
#endif

    printf("pp: ge4=%d ge99=%d f1=%d f2=%d neg=%d\n", ge4, ge99, f1, f2, NEG_VAL);
    printf("bw: %d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",
           __bitwidth(0), __bitwidth(1), __bitwidth(2), __bitwidth(3),
           __bitwidth(7), __bitwidth(8), __bitwidth(255), __bitwidth(256),
           __bitwidth(8191), __bitwidth(2147483647),
           __bitwidth(-1), __bitwidth(-2147483647 - 1));

#ifdef __OTCC_PY__
    printf("dialect=%d ver=%d\n", dialect, ver);
#endif
    return 0;
}
