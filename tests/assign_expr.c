#include <stdio.h>
unsigned h[4];
int main(void){ unsigned x = 5; int i = 1; unsigned short s = 7; unsigned char c = 9; int a = 70000;
 h[i] = x = x * 3 + 1; printf("%u %u\n", h[1], x);
 h[i] = s = a; printf("%u %u\n", h[1], s);
 h[i] = c = s + 250; printf("%u %u\n", h[1], c);
 x = s = c = a; printf("%u %u %u\n", x, s, c);
 return 0; }
