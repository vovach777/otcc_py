typedef int I; typedef char *S; typedef I *IP; typedef unsigned char U8;
I add(I a, I b){ return a + b; }
int main(){ I x = 2, y = 3; S s = "hi"; IP p = &x; U8 b[2]; b[0] = 250; b[0] = b[0] + 10;
  { typedef int J; J z = 9; x = x + z; }
  printf("%d %s %d %d %d\n", add(x, y), s, *p, b[0], (int)sizeof(I)); return 0; }
