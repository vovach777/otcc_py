int cnt;
int bump(int k){ cnt = cnt + k; return k; }
void nop(int a, int b){ }
void nop0(){ ; }
int main(){ int *a = malloc(4 * sizeof(int)); int i;
  nop(bump(1), bump(2)); nop0(); free(a + bump(100) - 100);
  for (i = 0; i < 3; nop(bump(10), 0)) i++;
  if (cnt > 0) nop0(); else nop(1, 2);
  while (cnt < 140) nop(bump(1), 0);
  printf("%d\n", cnt); return 0; }
