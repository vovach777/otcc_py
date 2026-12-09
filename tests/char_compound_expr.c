#include <stdio.h>
int h[4];
int main(void){
  char v = 100; unsigned char u = 100; int i = 1, k = 3;
  h[i] = v *= k; printf("%d %d\n", v, h[1]);
  h[i] = u *= k; printf("%u %d\n", u, h[1]);
  h[i] = u <<= 6; printf("%u %d\n", u, h[1]);
  h[i] = (v += 100); printf("%d %d\n", v, h[1]);
  return 0;
}
