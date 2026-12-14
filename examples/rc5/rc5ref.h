#ifndef RC5REF_H
#define RC5REF_H
#include <stdint.h>
typedef uint32_t WORD;
void RC5_SETUP(unsigned char *K);
void RC5_ENCRYPT(WORD *pt, WORD *ct);
void RC5_DECRYPT(WORD *ct, WORD *pt);
#endif
