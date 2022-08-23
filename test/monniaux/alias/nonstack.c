int foo(int *t) {
  int u[3];
  u[0] = t[0] + 1;
  u[1] = t[1] + 1;
  u[2] = t[2] + 1;
  return u[0] + u[1] + u[2];
}
