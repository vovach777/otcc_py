typedef int T;
int f(int T){ return T * 2; }
int g(){ T x = 3; { int T = 10; x = x + T; } { T y = 4; x = x + y; } return x; }
int h(){ int r = 0; { typedef short T; T z = 7; r = z; } { T w = 1; r = r + w; } return r; }
int main(){ T T2 = 1; printf("%d %d %d %d\n", f(4), g(), h(), T2); return 0; }
