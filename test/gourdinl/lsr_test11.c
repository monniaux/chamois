long main(long n) {
  long s = 0; long a = 7;
  for (long i = 0; i <= n; i += 3)
    s += i * a;
  return s;
}
