/* address of a local variable */
void inc(int *v) { *v = *v + 1; }
int main() {
    int x;
    x = 41; inc(&x);
    printf("%d\n", x);
    return 0;
}
