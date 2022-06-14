typedef struct a *b;
int c;
__inline__ int d() { return c; }
b e() {
  for (; d();)
    for (; d();)
      f();
}
