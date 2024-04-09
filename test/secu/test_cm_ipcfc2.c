int f(int x) {
  return x + 1;
}

int g(int x) {
  return x - 1;
}

int main(int argc, char **argv) {
  int (*func)(int);
  if(argc < 2) {
    func = &f;
  } else {
    func = &g;
  }
  return (*func)(20) * 2;
}
