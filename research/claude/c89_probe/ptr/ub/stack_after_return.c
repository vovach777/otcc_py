#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int *esc; void f(void){ int x = 5; esc = &x; } int main(void){ f(); return *esc; }
