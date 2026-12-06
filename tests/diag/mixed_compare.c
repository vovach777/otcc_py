/* signed vs unsigned comparison: C converts -1 to 4294967295 */
int main() {
    int a; unsigned int b;
    a = -1; b = 1;
    printf("%d %d\n", a < b, -1 < 1u);
    return 0;
}
