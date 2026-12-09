char Z[82][82], A, B;
int f = 0, g = 26;
void put(int y, int x, char c){ Z[y][x] = c; }
int main(){ int y, x, n = 0; char *row;
  for (y = 0; y < 82; y++) for (x = 0; x < 82; x++) Z[y][x] = ' ';
  for (y = 0; y < 5; y++) put(y, y * 2, 'A' + y);
  for (y = 0; y < 5; y++) { row = Z[y]; for (x = 0; x < 12; x++) putchar(row[x]); putchar(10); }
  for (y = 0; y < 82; y++) n += Z[y][y * 2 % 82] != ' ';
  printf("%d %d\n", n, (int)(Z[1] - Z[0])); return 0; }
