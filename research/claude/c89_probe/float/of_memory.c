float rsqrt(float n){ float y = n; int i; memcpy(&i, &y, 4); i = 0x5f3759df - (i >> 1); memcpy(&y, &i, 4); y = y * (1.5f - 0.5f * n * y * y); return y; }
int main(){ float v = 1.0f / 3.0f; unsigned char b[4]; float back; double acc = 0; int i; float *arr; double *d;
  memcpy(b, &v, 4); b[3] = b[3] ^ 128; memcpy(&back, b, 4);
  printf("1 %02x%02x%02x%02x %.9g\n", b[3], b[2], b[1], b[0], back);
  printf("2 %d %d\n", (int)sizeof(float), (int)sizeof(double));
  arr = malloc(4 * sizeof(float)); for (i = 0; i < 4; i++) arr[i] = i * 0.1f;
  for (i = 0; i < 4; i++) acc += arr[i];
  printf("3 %.17g %.9g\n", acc, arr[3]); free(arr);
  d = malloc(3 * sizeof(double)); d[0] = 0.1f; d[1] = d[0] * 3; d[2] = (float)d[1];
  printf("4 %.17g %.17g %.17g\n", d[0], d[1], d[2]); free(d);
  printf("5 %.9g %.9g\n", rsqrt(4.0f), rsqrt(2.0f));
  return 0; }
