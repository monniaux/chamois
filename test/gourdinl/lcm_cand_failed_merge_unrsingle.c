#include <stdbool.h>
int *a;
bool b() {
  for (unsigned c = 0;; c++)
    if (a[c] > a[c + 1])
      return;
}
