#include <stdbool.h>
#include <stddef.h>

#define BOOL bool
#define TRUE true
#define FALSE false

#define PIN_SIZE 4
#define TRY_COUNT 3

typedef unsigned char uint8_t;

__attribute__((harden("control_flow_checking")))
BOOL compare(uint8_t* a1, uint8_t* a2, unsigned int size)
{
    int i;
    for (i = 0; i < size; i++) {
        if (a1[i] != a2[i]) {
            return FALSE;
        }
    }
    return TRUE;
}

uint8_t card_pin[PIN_SIZE] = {1, 2, 3, 4};
uint8_t try_counter = TRY_COUNT;

__attribute__((harden("control_flow_checking")))
BOOL verify_pin(uint8_t* user_pin)
{
    if (try_counter > 0) {
        if (compare(user_pin, card_pin, PIN_SIZE)) {
            try_counter = TRY_COUNT;
            return TRUE;
        } else {
            try_counter--;
            return FALSE;
        }
    }
    return FALSE;
}

int main() {
  uint8_t user_pin[PIN_SIZE] = {0, 0, 0, 0};
  return verify_pin(user_pin);
}
