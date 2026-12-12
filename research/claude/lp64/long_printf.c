#include <stdio.h>
#include <stdint.h>
long g;
int main(void){
  long a = 2147483647; a = a + 1;           printf("1 %ld\n", a);
  long b = 2147483647; b += 1;              printf("2 %ld\n", b);
  long c = 2147483647L + 1;                 printf("3 %ld\n", c);
  int64_t d = 2147483647; d = d + 1;        printf("4 %lld\n", (long long)d);
  unsigned long u = 0; u = u - 1;           printf("5 %lu\n", u);
  uint64_t w = 0; w = w - 1;                printf("6 %llu\n", (unsigned long long)w);
  unsigned int ui = 3000000000u;            printf("7 %ld\n", ui + 1L);
  g = 2147483647; g = g + 1;                printf("8 %ld\n", g);
  long e = 1; e = e << 40;                  printf("9 %ld\n", e);
  return 0; }
