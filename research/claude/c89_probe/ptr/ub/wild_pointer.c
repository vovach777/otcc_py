#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(void){ intptr_t k = 12344; int *p = (int *)k; return *p; }
