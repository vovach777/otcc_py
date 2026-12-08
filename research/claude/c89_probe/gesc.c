int g = 5; int h; int *gp; int *tab[2];
static inline void bump(int *p){ *p = *p + 1; }
void set(int *p, int v){ *p = v; }
int get(){ return g + h; }
int main(){ bump(&g); set(&h, 40); tab[0] = &g; tab[1] = &h; *tab[1] = *tab[1] + 2; gp = &g; g = g * 2;
  printf("%d %d %d %d\n", g, h, get(), *gp); return 0; }
