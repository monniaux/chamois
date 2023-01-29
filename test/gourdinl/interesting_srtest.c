#define uint64_t unsigned long long
#define uint8_t unsigned char
uint64_t a() {
  int b, c;
  uint8_t d[1][2];
  for (b = 0; b < 1; b++)
    for (c = 0; c < 2; c++)
      d[b][c] = 1;
}
