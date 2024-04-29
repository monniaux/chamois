/*
Undefined behavior (here in comparison between pointers to different blocks) should not result in value analysis considering code to be unreachable. This program is compiled to an infinite loop with -fva-strict (strict value analysis), but should terminate if compiled without this option.
*/
#include <unistd.h>
#include <stdio.h>

int ta[1], tb[1];

int main() {
  alarm(1);
  int *p = ta;
  int c = 1;
  while(c) {
    if (p < tb) *p++;
    c = 0;
  }
  puts("OK");
  return 0;
}
