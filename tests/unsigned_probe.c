#include <stdio.h>
unsigned g = 7;
static unsigned short sg = 65535;
unsigned f(unsigned a, unsigned b){ return a*b - 1; }
unsigned char lo8(unsigned x){ return x; }
int main(void){
    unsigned a = 4000000000u, b = 3000000000u;
    unsigned r = a*b + a; unsigned s = a + b; unsigned z = 0; z--;
    unsigned char c = 200; int cc = c + c; unsigned char d = c + c;
    unsigned short h = 65535; int h2 = h + h; unsigned short h3 = h + 1;
    int i; unsigned k = 0; for (i = 0; i < 40; i++) k = k*31 + i;
    int neg = -1; unsigned w = neg; int back = a;
    unsigned q = a / 7u, m = a % 7u, sh = a >> 3, sl = a << 3;
    unsigned char cnt = 0; for (i = 0; i < 300; i++) cnt++;
    sg += 2;
    printf("%u %u %u %d %u %d %u %u %u %u %u %d\n", r, s, z, cc, d, h2, h3, k, f(a,b), lo8(a), w, back);
    printf("%u %u %u %u %u %u %u\n", q, m, sh, sl, cnt, sg, g >> 1);
    return 0;
}
