int g_p = 0;
int in_u8() { g_p++; return g_p; }
int f(int x) { return x + 1; }
int g(int x) { return x * 2; }
int main() {
    int a = 3; int b = 4;
    int s = f(a) + g(b);
    int x = in_u8();
    int y = in_u8();
    int z = (in_u8() && in_u8()) ? 1 : 0;
    int i = 0;
    i = i + 1;
    printf("%d %d %d %d %d\n", s, x, y, z, i);
    return 0;
}
