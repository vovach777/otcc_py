float half(float v){ return v / 2; }
double mix(float a, double b, int c){ return a * b + c; }
float acc(float *p, int n){ float s = 0; int i; for (i = 0; i < n; i++) s += p[i] * p[i]; return s; }
float gf = 0.3f; double gd[2] = {1.5, 2.5};
int main(){ float buf[8]; int i; float r; for (i = 0; i < 8; i++) buf[i] = 1.0f / (i + 1);
  r = half(3); printf("%.9g %.17g %.9g %.9g %.17g\n", r, mix(0.1f, 0.1, 2), acc(buf, 8), gf * 2, gd[0] + gd[1]);
  printf("%.9g %d\n", half(gf), (int)half(7.0)); return 0; }
