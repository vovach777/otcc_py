/* casts are already right in v6 except narrowing on assignment to int */
#ifndef __OTCC_PY__
int __bitwidth(int x) { return x ? (32 - __builtin_clz((unsigned int)x)) : 0; }
#endif
int main() {
    int x; int y;
    x = -1;
    y = (unsigned int)x;      printf("%d\n", y);   /* gcc -1, v6 4294967295 */
    y = (unsigned char)300;   printf("%d\n", y);
    y = (unsigned char)x;     printf("%d\n", y);
    y = (char)200;            printf("%d\n", y);
    y = (short)70000;         printf("%d\n", y);
    printf("%d %d %d\n", __bitwidth(0), __bitwidth(255), __bitwidth(-1));
    return 0;
}
