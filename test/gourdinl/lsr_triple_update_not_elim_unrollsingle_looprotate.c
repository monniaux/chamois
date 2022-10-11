struct {
  long a;
  long b;
  int c;
} * d;
long e;
void f() {
  long g;
  for (;;) {
    h(d[g]);
    g = 0;
    for (; e; g++) {
      i(d[g]);
      j(d[g]);
    }
  }
}
