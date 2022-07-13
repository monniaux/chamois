int g1, g2;
int f(int x, int y) {
  int a, b = 0;
  a = g1;
  while (b < g2) {
    y = g1 + x;
    b += y;
  }
  a = y;
  g1 += y;
  return a + b;
}
