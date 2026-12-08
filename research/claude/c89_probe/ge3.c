int main(){ int x = 1; int *tab[2]; tab[0] = &x; *tab[0] = 7; printf("%d\n", x); return 0; }
