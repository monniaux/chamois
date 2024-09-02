#define PIN_LENGTH 4

char expected[PIN_LENGTH] = { 1, 2, 3, 4 };

__attribute__((harden("control_flow_checking")))
int verify_pin(char entered[PIN_LENGTH]) {
  int i, ok = 1;
  for(i = 0; i < PIN_LENGTH; i++) {
    if(entered[i] != expected[i]) ok = 0;
  }
  return ok;
}

int main() {
  char entered[PIN_LENGTH] = { 0, 0, 0, 0 };
  if(verify_pin(entered)) {
    return 42;
  } else {
    return 1;
  }
}
