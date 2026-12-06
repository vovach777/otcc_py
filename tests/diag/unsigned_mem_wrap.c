/* unsigned memory: C wraps on store, otcc_py v6 raises ValueError */
int main() {
    unsigned int *p;
    p = (unsigned int *)malloc(4);
    p[0] = 4294967295; p[0] = p[0] + 1;
    printf("%d\n", p[0]);
    free(p);
    return 0;
}
