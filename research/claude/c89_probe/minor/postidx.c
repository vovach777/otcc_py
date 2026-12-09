int main(){ int a[5]; int i = 1; int *p = a; int x, y, z, w; a[0] = 10; a[1] = 11; a[2] = 12; a[3] = 13; a[4] = 14;
  x = i++ [a]; y = (p++)[2]; z = *p; w = i-- [a];
  printf("%d %d %d %d %d\n", x, y, z, w, i); return 0; }
