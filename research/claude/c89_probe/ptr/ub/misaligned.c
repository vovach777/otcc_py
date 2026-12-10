#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(void){ char buf[16] = {0}; int i = 1; int *p = (int *)(buf + i); return *p; }
