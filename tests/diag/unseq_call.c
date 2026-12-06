int g_p = 0;
int in_u8() { g_p++; return g_p; }
int main() {
    int v = in_u8() | (in_u8() << 8);
    printf("%d\n", v);
    return 0;
}
