#include "stdlib.h"
void a(int *b) {
  size_t c;
  for (; c; --c)
    b[c] = b;
}
