__attribute__((harden("control_flow_checking")))
int main() {
  int x = 0;

  while(x < 42) {
    x++;
  }

  return x;
}
