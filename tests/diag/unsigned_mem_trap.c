/* out-of-range store to unsigned memory must trap with C file:line */
int main() {
    unsigned char *b;
    b = (unsigned char *)malloc(4);
    b[0] = 256;
    free(b);
    return 0;
}
