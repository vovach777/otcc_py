#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    char c = 200;
    char c2 = -1;
    char a[4];
    a[0] = -48;
    a[1] = 127;
    unsigned char *u = (unsigned char *)a;
    const char *lit = "Мой";
    unsigned char *ulit = (unsigned char *)lit;
    printf("loc=%d %d\n", c, c2);
    c = 128;
    printf("loc2=%d\n", c);
    printf("arr=%d %d u=%d %d\n", a[0], a[1], u[0], u[1]);
    printf("lit=%d neg=%d ulit=%d\n", lit[0], lit[0] < 0, ulit[0]);
    printf("chlit=%d\n", '\xff');
    if (argc >= 2) {
        printf("argv0=%d neg=%d u=%d\n", argv[1][0], argv[1][0] < 0, (unsigned char)argv[1][0]);
    }
    return 0;
}
