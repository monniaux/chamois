double somme(int n, double *t) {
  double s= 0.0;
  int n2=n>>1;
  for(int i=0; i<n2;) { s += t[i++]; s += t[i++]; }
  return s;
}
