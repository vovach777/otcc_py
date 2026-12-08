int g2 = 7;
int *gp;
int main(){ gp = &g2; *gp = 9; printf("%d %d\n", *gp, g2); return 0; }
