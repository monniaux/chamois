#include <stdlib.h>
long a;
void b() {
  size_t c;
  long d[1];
  for (;;) {
    a = d;
    while (d[c])
      --c;
  }
}
