typedef struct {
  char a[2];
} b;
b c;
void d() {
  int e = 31;
  for (; e; e--)
    c.a[e] = c.a[e - 1];
}
