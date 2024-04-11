int fun(int* t, int x) {
  int s1 = t[x];   //a
  int s2 = s1 + 4; //b
  int s3 = s1 * 8; //c
  int s4 = s1 - 4; //d
  int s5 = s1 / 2; //e
  int s6 = s2 * s3;//f
  int s7 = s4 - s5;//g
  int s8 = s6 * s7;//h
  return s8;
}
