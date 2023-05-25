long main(long n) {
  long x;
  long y;
  long t;
  long p = 1;
  long a = 7;
  long b = 5;
  long c = 3;
Loop:
  if (p > n)
    return t;
  x = a * p;
  y = x + b;
  t = y + x;
  p += 1;
  goto Loop;
}
