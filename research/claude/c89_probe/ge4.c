int g = 5; int *tab[2];
int main(){ tab[0] = &g; *tab[0] = 9; printf("%d\n", g); return 0; }
