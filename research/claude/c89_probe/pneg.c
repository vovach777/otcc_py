int main(){ int *a = malloc(4 * sizeof(int)); int *p = a; a[0] = 1; p--; *p = 5; free(a); return 0; }
