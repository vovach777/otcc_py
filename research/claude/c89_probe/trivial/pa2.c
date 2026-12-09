char *words[] = {"zero", "one", "two"};
int *ptrs[3];
int vals[3];
int main(){ int i; char **p = words; for (i = 0; i < 3; i++) { vals[i] = i * 7; ptrs[i] = &vals[i]; }
  *ptrs[2] = *ptrs[2] + 1; p++;
  printf("%s %s %d %d %c %d\n", *p, words[2], vals[2], *ptrs[1], words[0][1], (int)sizeof(ptrs)); return 0; }
