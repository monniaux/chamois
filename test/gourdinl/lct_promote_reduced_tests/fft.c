int a[4];
void b() {
  int c, d;
  e(a);
  c = 0;
  for (; c < 4; c++)
    a[c] = d;
  for (; c < 2 * 4; c++)
    a[c] = d;
}
