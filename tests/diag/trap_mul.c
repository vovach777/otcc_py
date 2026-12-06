int f(int a) { return a * 65536; }
int main() {
    printf("%d\n", f(40000));
    return 0;
}
