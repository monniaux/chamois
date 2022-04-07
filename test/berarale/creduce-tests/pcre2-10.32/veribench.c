#include "cycles.h"
#include <stdio.h>
#include <stdint.h>

static cycle_t total_clock, last_start;


uint32_t dm_random_uint32(void) {
  static uint32_t current_dm_random=UINT32_C(0xDEADBEEF);
  current_dm_random = ((uint64_t) current_dm_random << 6) % UINT32_C(4294967291);
  return current_dm_random;
}

void clock_prepare(void) {
  cycle_count_config();
}

void clock_start(void) {
  last_start = get_cycle();
}

void clock_stop(void) {
  total_clock += get_cycle() - last_start;
}

cycle_t get_total_clock(void) {
  return total_clock;
}

cycle_t get_current_cycle(void) {
  return get_cycle();
}

void print_total_clock(void) {
  printf("\ntime cycles: %" PRcycle "\n", total_clock);
}

void printerr_total_clock(void) {
  fprintf(stderr, "\ntime cycles: %" PRcycle "\n", total_clock);
}


void do_nothing(char *s, ...){
}
