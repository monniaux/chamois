unsigned long foo(unsigned long n, unsigned long i,unsigned long s) {
  unsigned long a;
Entry:
  s=0;
Loop:
  if (i > n)
    return s;
  s = i<<3;
  i += 3;
  goto Loop;
}
