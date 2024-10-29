float a;
float *b;
float c();
void d() {
  float e;
  e += c();
  c(a);
  *b = e;
}
