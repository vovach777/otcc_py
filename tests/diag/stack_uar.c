/* stack-use-after-return: returning address of local array must trap on read */
int *bad_ptr() {
    int a[4];
    a[0] = 77;
    return &a[0];
}
int main() {
    int *p;
    p = bad_ptr();
    printf("%d\n", p[0]);
    return 0;
}
