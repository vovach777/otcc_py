#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(void){ int *a = malloc(4 * sizeof(int)); a[0] = 1; free(a); printf("%d\n", a[0]); return 0; }
