int g1, g2 = 7, *gp, ga[3] = {4, 5, 6};
char gs[] = "abc", *gq = "xyz";
int main(){ int x = 1, *p = &x, a[2], y; a[0] = 3; a[1] = 4; y = x + a[1]; gp = &g2;
  printf("%d %d %d %d %d %s %s %d\n", y, *p, *gp, ga[2], g1, gs, gq, (int)sizeof(gs)); return 0; }
