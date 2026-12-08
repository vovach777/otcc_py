int main(){ int *a = malloc(4 * sizeof(int)); int *p = a; p++; printf("%d\n", (int)(p - a)); free(a); return 0; }
