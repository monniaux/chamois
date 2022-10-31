extern void foo();

long bar(long *x){
  long s = x[0];
  for (int i=0; i < x[0]; i++) {
    foo();
    foo();
    s += x[0];
  }
  return s;
}
