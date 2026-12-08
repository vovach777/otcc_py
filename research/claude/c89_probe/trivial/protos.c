int *cc, ext3();
int twice();
int main(){ int P(); int q = P(3); printf("%d %d %d\n", q, twice(q), ext3()); return 0; }
int P(int x){ return x + 1; }
int twice(int y){ return 2 * y; }
int ext3(){ return 3; }
