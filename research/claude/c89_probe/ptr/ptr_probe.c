/* Pointer types without UB: T**, pointers stored in memory, pointer <-> integer, type punning
   through unsigned char *, memcpy between types, realloc, pointers into globals/locals/strings. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int g_arr[8] = {1, 2, 3, 4, 5, 6, 7, 8};
static int g_x = 42;
static int *g_p = &g_x;

static int sum(const int *p, int n) { int s = 0; while (n-- > 0) s += *p++; return s; }
static void bump(int *p) { (*p)++; }
static void set_ptr(int **pp, int *target) { *pp = target; }
static char *dup_str(const char *s) { size_t n = 1; char *d; while (s[n - 1]) n++; d = malloc(n); memcpy(d, s, n); return d; }

int main(void) {
  int i, j, local = 7, *lp = &local;
  int **m, *rows[3];
  char **words; const char *src = "alpha beta gamma";
  unsigned char *bytes; uint32_t w = 0x11223344u, w2;
  intptr_t ip; uintptr_t up; int *back; int *grow; double d = 1.5, d2;
  short sh[4] = {1, -2, 3, -4};

  /* T** : matrix of malloc'd rows */
  m = malloc(3 * sizeof(int *));
  for (i = 0; i < 3; i++) { m[i] = malloc(4 * sizeof(int)); for (j = 0; j < 4; j++) m[i][j] = i * 10 + j; }
  printf("m %d %d %d\n", m[0][0], m[1][2], m[2][3]);
  for (i = 0; i < 3; i++) rows[i] = m[2 - i];
  printf("rows %d %d\n", rows[0][1], *(*(rows + 2) + 3));
  /* pointer to pointer as out-parameter */
  set_ptr(&lp, &g_arr[5]); printf("out %d\n", *lp);
  bump(lp); bump(&local); bump(g_p); printf("bump %d %d %d\n", g_arr[5], local, g_x);
  /* char ** */
  words = malloc(3 * sizeof(char *));
  words[0] = dup_str(src); words[1] = dup_str(src + 6); words[2] = dup_str(src + 11);
  words[0][5] = 0; words[1][4] = 0;
  printf("words %s|%s|%s\n", words[0], words[1], words[2]);
  /* type punning through unsigned char * (little-endian) and memcpy */
  bytes = (unsigned char *)&w; printf("le %02x %02x %02x %02x\n", bytes[0], bytes[1], bytes[2], bytes[3]);
  bytes[0] = 0xAA; printf("w %08x\n", (unsigned)w);
  memcpy(&w2, &w, sizeof w); printf("w2 %08x\n", (unsigned)w2);
  memcpy(&d2, &d, sizeof d); printf("d2 %.2f\n", d2);
  bytes = (unsigned char *)sh; printf("sh %02x %02x\n", bytes[2], bytes[3]);
  /* pointer <-> integer round trip */
  ip = (intptr_t)&g_arr[2]; up = (uintptr_t)&g_arr[3];
  back = (int *)ip; printf("ip %d %d %d\n", *back, (int)(up - (uintptr_t)ip), *(int *)up);
  printf("null %d %d\n", (int *)0 == NULL, m != NULL);
  /* pointer arithmetic and comparison inside one object */
  printf("sum %d %d\n", sum(g_arr, 8), sum(g_arr + 2, 3));
  printf("cmp %d %d %d\n", &g_arr[1] < &g_arr[2], (int)(&g_arr[7] - &g_arr[0]), g_arr + 8 > g_arr);
  /* realloc keeps contents */
  grow = malloc(2 * sizeof(int)); grow[0] = 5; grow[1] = 6;
  grow = realloc(grow, 100 * sizeof(int)); grow[99] = 9;
  printf("realloc %d %d %d\n", grow[0], grow[1], grow[99]);
  /* string literal read through char * */
  printf("lit %c %c\n", "xyz"[1], *(src + 6));
  for (i = 0; i < 3; i++) { free(m[i]); free(words[i]); }
  free(m); free(words); free(grow);
  return 0;
}
