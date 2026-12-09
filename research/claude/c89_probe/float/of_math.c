int main(){ double x = 0.7, two = 2.0, m1 = -1.0, z = 0.0, h = 0.5, e1 = 1.0, k = 10.0, n25 = -2.5;
  printf("1 %.17g %.17g %.17g %.17g\n", sqrt(two), sin(x), cos(x), atan2(m1, -two));
  printf("2 %.17g %.17g %.17g %.17g\n", floor(n25), ceil(n25), fabs(-3.25), pow(two, h));
  printf("3 %.17g %.17g %.17g\n", exp(e1), log(k), fmod(7.5, two));
  printf("4 %g %g %d %d\n", e1 / z, m1 / z, isnan(sqrt(m1)) != 0, isinf(log(z)) != 0);
  return 0; }
