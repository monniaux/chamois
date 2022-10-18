long d;
long e;

typedef struct {
  int validlevel;
  long c;
} * CLAUSE;

void fn1() {
  CLAUSE a;
  a->c = 0;
  a->validlevel = 0;
  if (a->c) {
    e += 1;
    d = 1;
  }
}
