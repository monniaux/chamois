int a[1];
void b() {
  for (;;) {
    c(a);
    int d = c;
    while (d > 0) {
      d--;
      a[d]++;
    }
  }
}
