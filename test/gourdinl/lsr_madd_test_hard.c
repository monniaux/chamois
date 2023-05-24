long main(long n) {
  long res;
  long x1;long x2;
  long y1; long y2;
  long t1;long t2;
  long p1; long p2;
  long q1; long q2;
  long a1 = 8; long a2 = 71;
  long b1 = 5; long b2 = 128;
Loop:
  if (q1 > n)
    return res;
  x1 = a1 * p1; x2 = a2 * p2;
  y1 = b1 * q1; y2 = b2 * q2;
  t1 = x1 + y1; t2 = x2 + y2;
  res = t1 + t2;
  p1 += 1; p2 += 2;
  q1 += 3; q2 += 33;
  goto Loop;
}
