#include <stdio.h>
#include <stdlib.h>

#ifndef __OTCC_PY__
int *__fopen_r(unsigned char *path) { return (int *)fopen((const char *)path, "rb"); }
int __fgetc(int *f) { return fgetc((FILE *)f); }
void __fclose(int *f) { fclose((FILE *)f); }
#endif

int my_strlen(char *s) {
    int n = 0;
    while (s[n] != 0) n++;
    return n;
}

int main(int argc, char **argv) {
    int i = 1;
    while (i < argc) {
        int len = my_strlen(argv[i]);
        printf("[%s] len=%d bytes=", argv[i], len);
        int j = 0;
        while (j < len) {
            if (j > 0) printf(",");
            printf("%d", argv[i][j]);
            j++;
        }
        printf("\n");
        i++;
    }
    if (argc >= 2) {
        int *fp = __fopen_r((unsigned char *)argv[1]);
        if (fp == 0) {
            printf("open=FAIL\n");
        } else {
            int cnt = 0;
            int sum = 0;
            while (1) {
                int c = __fgetc(fp);
                if (c < 0) break;
                cnt++;
                sum = sum + c;
            }
            __fclose(fp);
            printf("open=OK cnt=%d sum=%d\n", cnt, sum);
        }
    }
    return 0;
}
