long main(long n) {
  long t;
  long x;
  long y;
  long p = 1;
  long q = 3;
  long a = 7;
  long b = 5;
Loop:
  if (q > n)
    return t;
  x = a * p;
  y = b * q;
  t = x + y;
  p += 1;
  q += 3;
  goto Loop;
}
