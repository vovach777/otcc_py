int main(){ double r[7]; int i; double m1 = -1.0, z = 0.0, two = 2.0, big = 1000.0, one = 1.0;
  r[0] = sqrt(m1); r[1] = log(z); r[2] = log(m1); r[3] = acos(two); r[4] = pow(z, m1); r[5] = exp(big); r[6] = fmod(one, z);
  for (i = 0; i < 7; i++) printf("%d:%d%d%d ", i, isnan(r[i]) != 0, isinf(r[i]) != 0, r[i] > 0);
  printf("\n%g %g %g\n", log(z), pow(z, m1), -exp(big)); return 0; }
