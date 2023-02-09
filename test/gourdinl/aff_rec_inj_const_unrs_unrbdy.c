typedef long value;
typedef unsigned long mlsize_t;
void f(value, value);
void a(void) {
  value *b;
  while (1) {
    mlsize_t c;
    b += c;
    b += 3;
    int d, g;
    value e;
    for (g = 0; g < d; g++)
      e = b[g];
    for (; g < d; g++)
      f(e, b[g]);
  }
}

