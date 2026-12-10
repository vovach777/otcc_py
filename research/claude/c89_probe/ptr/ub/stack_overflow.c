#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv){ int a[4] = {0}; int *p = a; return p[3 + argc]; }
