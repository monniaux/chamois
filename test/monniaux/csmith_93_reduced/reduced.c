#include <stdint.h>
#include <stdio.h>
uint32_t j, al, ae, e;
union d {
  int32_t b;
};
union d f[][1][1] = {5, 1};
int *cm[0];
static void c(uint32_t a, int b) { printf("checksum = %X\n", a); }
int16_t bc(int32_t, int64_t, uint16_t, union d, uint8_t);
int32_t be(int8_t, int32_t *);
static uint64_t bf() {
  uint32_t bg = 1;
  int16_t bj = 2;
  bc(bj, e, bg, f[0][1][0], f[0][1][0].b);
  return 1;
}
int16_t bc(int32_t bx, int64_t by, uint16_t bz, union d a, uint8_t b) {
  int32_t *g = &ae;
  be(0, g);
  return bx;
}
int32_t be(int8_t cn, int32_t *co) {
  int i = 0;
  cm[i] = &al;
  return cn;
}
int main() {
  int da = bf();
  c(j, da);
}
