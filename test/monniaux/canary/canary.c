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

void attack(void) {
  vulnerable(10, (void*) &quack);
}

int main() {
  attack();
  puts("normal");
  return 0;
}
