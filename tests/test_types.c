#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int sum_u8(unsigned char *p, int n) {
    int s = 0;
    int i = 0;
    while (i < n) {
        s += p[i];
        i++;
    }
    return s;
}

int sum_i16(short *p, int n) {
    int s = 0;
    int i = 0;
    while (i < n) {
        s += p[i];
        i++;
    }
    return s;
}

int main() {
    /* 1. sizeof */
    printf("sz=%d,%d,%d,%d,%d,%d,%d\n",
           (int)sizeof(char), (int)sizeof(unsigned char),
           (int)sizeof(short), (int)sizeof(unsigned short),
           (int)sizeof(int), (int)sizeof(unsigned int),
           (int)sizeof(int *));

    /* 2. Typed arrays: u8, i8, i16, u16 */
    unsigned char *u8 = malloc(4 * sizeof(unsigned char));
    u8[0] = 0; u8[1] = 127; u8[2] = 128; u8[3] = 255;

    signed char *i8 = malloc(4);
    i8[0] = -128; i8[1] = -1; i8[2] = 0; i8[3] = 127;

    short *i16 = malloc(4 * sizeof(short));
    i16[0] = -32768; i16[1] = -1; i16[2] = 1000; i16[3] = 32767;

    unsigned short *u16 = malloc(4 * sizeof(unsigned short));
    u16[0] = 0; u16[1] = 32768; u16[2] = 65535; u16[3] = 12345;

    printf("u8=%d i8=%d,%d i16=%d u16=%d,%d\n",
           sum_u8(u8, 4), i8[0], i8[3], sum_i16(i16, 4), u16[1], u16[2]);

    /* 3. Zero-copy aliasing: int32 <-> uint16[2] <-> uint8[4] (little-endian) */
    int *a = malloc(4 * sizeof(int));
    a[0] = 0x12345678;
    a[1] = 0x0A0B0C0D;
    unsigned char *ab = (unsigned char *)a;
    unsigned short *as = (unsigned short *)a;
    printf("alias_b=%d,%d,%d,%d alias_s=%d,%d\n",
           ab[0], ab[1], ab[2], ab[3], as[0], as[1]);

    /* 4. Pointer arithmetic + cast */
    unsigned char *ab1 = (unsigned char *)(a + 1);
    unsigned short *as1 = (unsigned short *)(a + 1);
    printf("pcast=%d,%d,%d,%d s1=%d,%d neg=%d\n",
           ab1[0], ab1[1], ab1[2], ab1[3], as1[0], as1[1], ab1[-1]);

    /* 5. Mutate via byte view, read back via int32 view */
    ab[0] = 1;
    ab[1] = 2;
    ab[2] = 3;
    ab[3] = 4;
    printf("mut_i32=%d\n", a[0]);

    /* 6. Scalar casts */
    int x = -1;
    int y = 300;
    printf("scast=%d,%d,%d,%d,%d\n",
           (unsigned char)x, (signed char)255,
           (unsigned short)x, (short)65535,
           (unsigned char)y);

    /* 7. Direct indexed cast expression */
    printf("idxcast=%d\n", ((unsigned char *)a)[2]);

    /* 8. memset / memcpy / memmove (including overlap & _Ptr offsets) */
    unsigned char *m = malloc(16);
    memset(m, 0x5A, 16);
    memset(m + 4, 0, 4);
    int *m_copy = malloc(4 * sizeof(int));
    memcpy(m_copy, m, 16);
    printf("mset=%d,%d,%d,%d mcpy=%d,%d\n", m[0], m[4], m[7], m[8], m_copy[0], m_copy[1]);

    int i = 0;
    while (i < 8) { m[i] = i + 1; i++; }
    memmove(m + 2, m, 6); /* overlapping forward: 1,2,1,2,3,4,5,6 */
    printf("mmov1=%d,%d,%d,%d,%d,%d,%d,%d\n", m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7]);
    memmove(m, m + 2, 6); /* overlapping backward: 1,2,3,4,5,6,5,6 */
    printf("mmov2=%d,%d,%d,%d,%d,%d,%d,%d\n", m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7]);

    free(m); free(m_copy);
    free(u8); free(i8); free(i16); free(u16); free(a);
    return 0;
}
