int foo(int *x) {
  return __builtin_secu_wd_int(x[3]) + 7;
}
int main() {
  int x[4] = {2,4,8,7};
  return foo(x);
}
