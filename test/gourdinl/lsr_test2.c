long* main(long *x, long n) {
  long l = 10;
  for(long i = 0; i < n; i++) {
    x[i] = l * i;
    // essayer de toucher i encore pour accumuler les additions à réduire
  }
  return x;
}
