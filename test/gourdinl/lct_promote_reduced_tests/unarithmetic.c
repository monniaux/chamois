int a[1], b[1];
void c() {
  int d;
  for (; d; d--)
    b[d] = c;
  for (; d == a; d--)
    ;
  while (d > 0) {
    d--;
    b[d]++;
  }
}
