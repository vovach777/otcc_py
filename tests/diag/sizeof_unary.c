/* C89 3.3.3: sizeof unary-expression without parentheses */
int main() {
    int buf[12]; int *p; unsigned short *q; char c; int n; int y;
    p = (int *)malloc(4 * sizeof *p);
    q = (unsigned short *)malloc(3 * sizeof *q);
    n = 5;
    printf("%d %d %d %d\n", sizeof *p, sizeof *q, sizeof c, sizeof buf);
    printf("%d\n", sizeof buf / sizeof buf[0]);
    printf("%d %d\n", sizeof c + 1, sizeof *q * n);
    y = sizeof (int) * n;          /* sizeof(int) times n, not sizeof((int)*n) */
    printf("%d\n", y);
    printf("%d\n", sizeof (buf) / sizeof (buf[0]));
    free(p); free(q);
    return 0;
}
