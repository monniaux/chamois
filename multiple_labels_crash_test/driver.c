#include <stdio.h>
#include "init.h"

extern void init ();
extern void foo ();
extern unsigned long long int checksum ();

int main () {
    init ();
    foo ();
    printf("%llu\n", checksum ());    return 0;
}