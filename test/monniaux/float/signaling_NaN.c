#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>

#ifndef __COMPCERT__
union float_bits {
  float f;
  uint32_t i32;
};

float __builtin_float_of_bits(uint32_t x) {
  union float_bits u;
  u.i32 = x;
  return u.f;
}
uint32_t __builtin_bits_of_float(float x) {
  union float_bits u;
  u.f = x;
  return u.i32;
}
#endif

int main() {
  float s =__builtin_float_of_bits(UINT32_C(0xFF8FFFFF));
  float q = s + 0.0;
  uint32_t s1 = __builtin_bits_of_float(s);
  uint32_t q1 = __builtin_bits_of_float(q);
  printf("%d\t%" PRIx32 "\t%" PRIx32 "\n", s1 == q1, s1, q1);
  return 0;
}
