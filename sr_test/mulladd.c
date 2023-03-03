unsigned long foo(unsigned long n) {
  unsigned long a,t,s,i,x ;
Entry:
  s = 3;
  a = 7;
  i = 1;
  goto Loop;
Loop:
  if (i >= 5)
    return t;
  t = i * a + s;
  s += 1;
  i += 3;
  goto Loop;
}
