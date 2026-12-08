int g = 5;
int *tab[2];
int main(){ int x = 1; int *loc[3]; char *names[3]; names[0] = "ab"; names[1] = "cd";
  loc[0] = &x; *loc[0] = 7; tab[0] = &g; tab[1] = &x; *tab[0] = *tab[0] + *tab[1];
  printf("%d %d %s %s %d\n", x, g, names[1], names[0], *loc[0]); return 0; }
