#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>

/*uint32_t summing(uint8_t *t, int m, int n) {
  uint32_t s = 0;
  for(int i=0; i<m; i++) {
    for(int j=0; j<n; j++) s += t[j];
  }
  return s;
}*/

int summing1(uint8_t *t, int n) {
  int s = 0;
  for(int j=0; j<n; j++) s += t[j];
  return s;
}

