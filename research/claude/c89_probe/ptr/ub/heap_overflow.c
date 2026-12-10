#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(void){ int *a = malloc(4 * sizeof(int)); int i = 4; a[i] = 1; printf("%d\n", a[0]); free(a); return 0; }
