int iabs(int v) { return v < 0 ? -v : v; }
int imax(int a, int b) { return a > b ? a : b; }
int main() {
    int a = -3; int b = 5; int s;
    s = iabs(a) + iabs(b);
    s = imax(iabs(a), iabs(b));
    printf("%d\n", s);
    return 0;
}
