unsigned long foo(unsigned long n) {
  unsigned long a,t,b,i ;
Entry:
  b = 2;
  i = 1;
  a = 7;
  goto Loop;
Loop:
  if (i >= 5)
    return t;
  t = b+i*a;
  i += 3;
  b += 1;
  goto Loop;
}
