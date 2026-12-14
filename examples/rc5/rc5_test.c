#include <stdio.h>
#include "rc5ref.h"

int main(void) {
    unsigned char key[16];
    WORD pt[2], ct[2], dt[2];
    int i, j;

    /* Rivest 1995 RC5-32/12/16 vector #1 (all-zero key & plaintext -> eedba521 6d8f4b15) */
    for (i = 0; i < 16; i++) key[i] = 0;
    pt[0] = 0; pt[1] = 0;
    RC5_SETUP(key);
    RC5_ENCRYPT(pt, ct);
    RC5_DECRYPT(ct, dt);
    printf("V1 ct=%08x %08x dt=%08x %08x match=%d\n",
           ct[0], ct[1], dt[0], dt[1], (dt[0] == pt[0] && dt[1] == pt[1]) ? 1 : 0);

    for (j = 1; j <= 5; j++) {
        for (i = 0; i < 16; i++) key[i] = (unsigned char)((j * 17 + i * 31) & 255);
        pt[0] = (WORD)(0x12345678u + (WORD)j * 0x11111111u);
        pt[1] = (WORD)(0x9abcdef0u ^ (WORD)j * 0x0f0f0f0fu);
        RC5_SETUP(key);
        RC5_ENCRYPT(pt, ct);
        RC5_DECRYPT(ct, dt);
        printf("T%d ct=%08x %08x dt=%08x %08x match=%d\n",
               j, ct[0], ct[1], dt[0], dt[1], (dt[0] == pt[0] && dt[1] == pt[1]) ? 1 : 0);
    }
    return 0;
}
