struct toto {
  int i, j, k, l;
  double x, y, z;
} foo;

void incr(void) {
  foo.i++;
  foo.j++;
  foo.k++;
  foo.l++;
  foo.x++;
  foo.y++;
  foo.z++;
}

int main() {
  for(int i=0; i<100000000; i++)
    incr();
}
