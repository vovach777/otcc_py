#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int g[8]; int h[8]; int main(int argc, char **argv){ int *p = g; p[7 + argc] = 1; return h[0]; }
