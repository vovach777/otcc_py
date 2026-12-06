/* sizeof(type) is right; sizeof(expression) is always 4 in v6 */
int main() {
    int *p; unsigned short *q; char c;
    printf("%d %d %d %d %d\n", sizeof(int), sizeof(char), sizeof(short), sizeof(unsigned short), sizeof(int *));
    printf("%d %d %d\n", sizeof(c), sizeof(p), sizeof(*q));
    return 0;
}
