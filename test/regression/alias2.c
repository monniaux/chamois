#include <stdio.h>
#include <stdlib.h>

void sighandler(int signum) {
  puts("normally crashed");
  exit(0);
}

#ifdef unix

#define _POSIX_C_SOURCE 1
#include <signal.h>

int x;

int f(_Bool b)
{
  int * p = b ? &x : (int *) 0x1000;
  x = 42;
  return *p;
}

int main() {
  struct sigaction act_h;
  struct sigaction old_act;
  act_h.sa_handler = sighandler;
  sigaction(SIGSEGV,&act_h,&old_act);
  
  printf("%d\n", f(0));
  return 0;
}

#else
int main() {
  sighandler(0);
}
#endif
