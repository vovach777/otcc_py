/* local array: v6 prints "# SYNTAX_ERROR" as a comment and exits 0 */
int main() {
    int a[10]; int i; int s;
    s = 0;
    for (i = 0; i < 10; i++) a[i] = i * i;
    for (i = 0; i < 10; i++) s = s + a[i];
    printf("%d %d\n", s, sizeof(a));
    return 0;
}
