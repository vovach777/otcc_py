#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(void){ int *a = malloc(4 * sizeof(int)), *b; a[0] = 1; b = realloc(a, 4000 * sizeof(int)); printf("%d\n", a[0]); free(b); return 0; }
