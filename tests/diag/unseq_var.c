int main() {
    int a[4];
    int i = 0;
    a[i] = i++;
    i = i++ + 1;
    printf("%d %d\n", a[0], i);
    return 0;
}
