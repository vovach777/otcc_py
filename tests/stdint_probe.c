#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
static uint32_t fnv1a(const char *s){ uint32_t h = 2166136261u; while (*s) { h ^= (uint8_t)*s++; h *= 16777619u; } return h; }
static uint64_t mix64(uint64_t x){ x ^= x >> 33; x *= ((uint64_t)0xff51afd7u << 32) | 0xed558ccdu; x ^= x >> 33; return x; }
int main(void){
    uint8_t b = 250; b += 10; /* wraps to 4 */
    uint8_t p = 200; int pp = p + p; /* promoted: 400 */
    uint16_t w = 65535; w++; /* 0 */
    int16_t s16 = -32768; int32_t i32 = INT32_MIN; uint32_t u32 = UINT32_MAX;
    int64_t big = 3000000000u; big *= 3; /* 9000000000 */
    uint64_t u64 = UINT64_MAX; u64 += 2; /* 1 */
    int_fast16_t k; uint_fast32_t acc = 0; int_least8_t l8 = -100; uint_least16_t l16 = 60000;
    for (k = 0; k < 1000; k++) acc += (uint_fast32_t)k * k;
    printf("%u %d %u %d %d %u\n", (unsigned)b, pp, (unsigned)w, (int)s16, (int)i32, (unsigned)u32);
    printf("%" PRId64 " %" PRIu64 " %" PRId64 " %" PRIu64 "\n", big, u64, INT64_MIN, UINT64_MAX);
    printf("%u %d %u %u\n", (unsigned)acc, (int)l8, (unsigned)l16, fnv1a("otcc_py"));
    printf("%" PRIx64 "\n", mix64(((uint64_t)0x01234567u << 32) | 0x89abcdefu));
    printf("%d %d %d %d\n", INT_FAST8_MAX >= 127, UINT_FAST16_MAX >= 65535u, INT_FAST32_MAX >= 2147483647, INT8_MIN == -128);
    printf("%d %d\n", (int)sizeof(int32_t), (int)sizeof(uint64_t));
    return 0;
}
