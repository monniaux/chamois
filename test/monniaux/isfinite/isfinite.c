#include <stdint.h>
#include <stdio.h>
#include <stdbool.h>
#include <float.h>
#include <math.h>
#include <assert.h>

inline bool is_float_finite_builtin(float x) {
  return __builtin_isfinite(x);
}

inline bool is_double_finite_builtin(double x) {
  return __builtin_isfinite(x);
}

inline bool is_float_finite_lib(float x) {
  return isfinite(x);
}

inline bool is_double_finite_lib(double x) {
  return isfinite(x);
}

#ifdef __COMPCERT__
#if 0
inline bool is_float_finite_bitmask(float x) {
  const uint32_t mask = UINT32_C(0x7F800000);
  return (__builtin_bits_of_float(x) & mask) != mask;
}
#elif 0
inline bool is_float_finite_bitmask(float x) {
  const uint32_t mask = 0xFF;
  return ((__builtin_bits_of_float(x) >> 23) & mask) != mask;
}
#else
inline bool is_float_finite_bitmask(float x) {
  const uint32_t b = __builtin_bits_of_float(x);
  return (uint8_t) (b >> 23) != UINT8_C(0xFF);
}
#endif
#endif

bool is_float_finite_bitmask_noinline(float x) {
  const uint32_t b = __builtin_bits_of_float(x);
  return (uint8_t) (b >> 23) != UINT8_C(0xFF);
}

static float values[] = {+0.0f, -0.0f,
			 +1.0f/0.0f, -1.0f/0.0f,
			 +0.0f/0.0f, -0.0f/0.0f,
			 1.0f, -1.0f,
			 342.f, -342.f,
			 1.40129846E-45f, -1.40129846E-45f,
			 FLT_MIN, -FLT_MIN,
                         FLT_MAX, -FLT_MAX };
int main() {
#if 0
  for(int i=0; i<sizeof(values)/sizeof(values[0]); i++) {
    float v = values[i];
    uint32_t bits = __builtin_bits_of_float(v);
    bool c1 = is_float_finite_builtin(v);
    bool c2 = is_float_finite_lib(v);
    bool c3 = is_float_finite_bitmask(v);
    printf("%g %08x %d %d %d\n", v, bits, c1, c2, c3); 
  }
#else
  int count = 0;
  for(int i=0; i<10000000; i++) {
    float *p = values;
    for(int idx=0; idx < sizeof(values)/sizeof(values[0]); idx++) {
      float v = *(p++);
      if (is_float_finite_bitmask(v)) count++;
    }
  }
  printf("%d\n", count);
#endif
}
