__attribute__((harden("control_flow_checking")))
int main(int argc, char **argv) {
  int a = 0;
  switch(argc) {
    case 1:
      a += 2;
      break;
    case 2:
      a += 3;
      break;
    case 3:
      a += 4;
      break;
    case 4:
      a += 5;
      break;
    case 5:
      a += 6;
      break;
    case 6:
      a += 7;
      break;
    case 8:
      a += 9;
      break;
  }
  return a;
}
