int a[1], b[1];
void c() {
  int d = 1;
  for (; d >= 0; d--)
    a[d] = 2;
  d = c;
  while (d > 0) {
    d--;
    b[d]++;
  }
}
