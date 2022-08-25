long main(long x, long y, long n) {
  long l;
  long r = x;
  for(l = y; l < n; l++) {
    r += l * 10;
  }
  return r;
}
