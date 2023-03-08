void foo(unsigned long n, unsigned long i, unsigned long *t) {
  unsigned long a;
Entry:
  a = 7;
  goto Loop;
Loop:
  if (i > n)
    return;
  t[i] = i*a;
  i += 3;
  goto Loop;
}
