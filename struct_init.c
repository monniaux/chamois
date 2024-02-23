#include "struct_init.h"

struct vec my_v[10];

void init_v(void) {
  for(long i=0; i<10; i++) {
    my_v[i].x = 42;
  }
}
