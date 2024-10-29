struct {
  int a;
  int b;
} c[5];
long d() {
  int e = 0;
  for (; e < 5; ++e)
    c[e].a = d();
  c[e].b = 0;
}
