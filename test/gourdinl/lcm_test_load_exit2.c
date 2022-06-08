char *a;
int b, c;
void d() {
  int e = 0;
  for (; e < 6; e++) {
    c = a[e] + a[e + 1];
    if (c)
      b = c;
  }
}
