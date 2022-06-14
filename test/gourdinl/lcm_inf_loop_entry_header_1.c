#include <unistd.h>
int a;
void b(c) {
again:
  write(a, b, c);
  if (c)
    c = 1;
  goto again;
}