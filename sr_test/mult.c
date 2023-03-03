unsigned long foo(unsigned long n, unsigned long i) {
  unsigned long s, a;
Entry:
  s = 0;
  a = 7;
  goto Loop;
Loop:
  if (i > n)
    return s;
  s += i*a;
  i += 3;
  goto Loop;
}