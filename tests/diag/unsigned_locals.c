/* scalar unsigned locals: C wraps mod 2^N, otcc_py v6 keeps bigint */
int main() {
    unsigned int a; unsigned char c; unsigned short s;
    a = 4294967295; a = a + 1;
    c = 255; c = c + 1;
    s = 0; s = s - 1;
    printf("%d %d %d\n", a, c, s);
    return 0;
}
