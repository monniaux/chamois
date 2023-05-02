/* This program should run and produce a segmentation fault on all current Unix-like systems (except KVX, which does not define __unix__ so this is not a problem). This segmentation fault is caught and prints a 'normally crashed' message.

If too agressive optimization occurs, by strictly following C semantics, 42 is printed instead.
 */
const char message[] = "normally crashed";

#ifdef __unix__
#define _POSIX_C_SOURCE 1

#include <stdio.h>
#include <stdlib.h>

#include <signal.h>

void sighandler(int signum) {
  puts(message);
  exit(0);
}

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
#include <stdio.h>

int main() {
  puts(message);
}
#endif
