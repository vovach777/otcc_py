#include <stdio.h>
#include <stdlib.h>

int side_eff;
int bump() {
    side_eff = side_eff + 1;
    return 1;
}

int main() {
    /* 1. Assignment as expression: while ((c = getchar()) != -1) & x = y = 0 */
    int c;
    int sum = 0;
    while ((c = getchar()) != -1) sum += c;

    int x, y;
    x = y = 7;

    /* 2. a[i++] inside expression (no double eval of index) */
    int *a = malloc(8 * 4);
    int i = 0;
    while (i < 8) { a[i] = i * 10; i++; }
    int v1 = a[2]++;
    int v2 = a[2];

    /* 3. Pointer arithmetic p + k */
    int *p = a + 3;
    int pv = p[0] + p[2]; /* a[3] + a[5] = 30 + 50 = 80 */

    /* 4. for with continue (step must execute on continue!) */
    int fsum = 0;
    for (int k = 0; k < 10; k++) {
        if (k % 2 == 0) continue;
        fsum += k; /* 1+3+5+7+9 = 25 */
    }

    /* 5. Negative / and % truncation toward zero */
    int d1 = (-7) / 2;   /* -3 */
    int m1 = (-7) % 2;   /* -1 */
    int d2 = 7 / (-2);   /* -3 */
    int m2 = 7 % (-2);   /* 1 */

    /* 6. && and || returning 0/1 with short-circuit */
    side_eff = 0;
    int sc1 = (0 && bump());
    int sc2 = (1 || bump());
    int sc3 = (5 && 9);
    int sc4 = (0 || 7);

    /* 7. Ternary ?: */
    int t1 = (x == 7) ? 111 : 222;
    int t2 = (x == 8) ? 111 : 222;

    printf("sum=%d xy=%d,%d ainc=%d,%d ptr=%d for=%d div=%d,%d,%d,%d sc=%d,%d,%d,%d,%d tern=%d,%d\n",
           sum, x, y, v1, v2, pv, fsum, d1, m1, d2, m2, side_eff, sc1, sc2, sc3, sc4, t1, t2);
    exit(0);
}
