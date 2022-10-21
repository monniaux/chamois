long main(long x, long n) {
  long l = 10;
  long y = 0;
  long a, b, c;
  for(int i = 0; i < n; i++) {
    a = x << 2;
    b = x << 3;
    c = a + b;
    y = c + c;
    /*y += x * l;*/
    x += 3;
  }
  return x+y;
}
