int fun(int x, int y, int z) {
  if (x) {
    int* e;
    e[312] = 213;
  }
  return x + y + z;
}
