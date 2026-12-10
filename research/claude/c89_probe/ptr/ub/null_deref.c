#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv){ int *p = argc > 5 ? malloc(4) : NULL; return *p; }
