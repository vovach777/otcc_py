#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(void){ int *a = malloc(16); free(a); free(a); return 0; }
