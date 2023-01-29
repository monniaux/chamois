void a() {
  int *b;
  int c = 0;
  for (; c < 3; b++, c++)
    d(b[c]);
}
