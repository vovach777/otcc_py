/* u32 arithmetic: overflow wrap on + - * << ~ unary-, preserved across >> & | ^ / % */
int main() {
    int a; int b; int x;
    a = 2000000000;
    b = 2000000000;
    printf("%d\n", (int)(((unsigned int)a + (unsigned int)b) >> 1));
    printf("%d\n", (int)(~(unsigned int)0 >> 28));
    x = 12345;
    printf("%d\n", (int)(((unsigned int)x * 2654435761u) >> 16));
    x = -1;
    printf("%d\n", (int)(((unsigned int)x * 2654435761u) >> 16));
    printf("%d\n", (int)(-(unsigned int)1 >> 24));
    printf("%d\n", (int)((((unsigned int)1 << 31) + ((unsigned int)1 << 31)) >> 1));
    return 0;
}
