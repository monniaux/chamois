
int main(int argc, char **argv){
  long s = 3;
  long a = 7;
  long t;
  long i = 1;
  while (i < 5) {
     t = s+i*a;
     i += 3;
  }
  return t;
}
