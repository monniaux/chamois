int a[1];
int b;
void c() {
  for (;;) {
    int d = b;
    while (d > 0) {
      d--;
      a[d]++;
    }
  }
}
