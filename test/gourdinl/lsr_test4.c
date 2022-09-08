typedef long a;
#define b(c) (a)(c * (1 << 16))
void d() {
  a *f;
  a e;
  for (; e; e++)
    f[0] = b(0.29900) * e;
}
