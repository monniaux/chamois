unsigned long foo(unsigned long n, unsigned long i) {
  unsigned long a, t, s, v;
Entry:
  t = 0;
  s = 0;
  a = 7;
  v = 0;
  goto Loop;
Loop:
  if (i > n)
    return s;
  t = i*a;
  v = t+t;
  s += v;
  i += 3;
  goto Loop;
}
