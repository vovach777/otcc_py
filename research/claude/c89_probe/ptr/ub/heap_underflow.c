#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(void){ int *a = malloc(4 * sizeof(int)); int i = -1; a[i] = 1; free(a); return 0; }
