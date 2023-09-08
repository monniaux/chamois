#include <stdio.h>
#include <stdlib.h>

void quack(void) {
  puts("quack");
  exit(1);
}

void vulnerable(int i, void* stuff) {
  void *t[10];
  t[i] = stuff;
}

void attack(int n) {
  vulnerable(n, (void*) &quack);
}

int main(int argc, char **argv) {
  int n= argc>=2 ? atoi(argv[1]) : 10;
  attack(n);
  puts("normal");
  return 0;
}
