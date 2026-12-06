/* --trap: no overflow here, output must equal gcc and plain build */
int main() {
    int i; int s; int m;
    s = 0; m = 1;
    for (i = 0; i < 500; i++) { s += i * i; m = (m * 31 + i) & 0xFFFF; }
    s = s << 3; s = -s; s--;
    printf("%d %d\n", s, m);
    printf("%d\n", 2147483647 & 255);
    return 0;
}
