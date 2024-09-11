#include <stdio.h>

struct s1 {
  int a;
  int b;
};

struct s2 {
  char a;
  char b;
  char c;
};

struct s3 {
  char a;
  int b;
};

struct s4 {
  short a;
  short b;
  short c;
};

struct s5 {
  int a;
  char b;
  short c;
};

struct s6 {
  double a;
  double b;
  double c;
};

struct s7 {
  double a;
  double b;
  double c;
  char d;
};

struct s1 g1 = { 0, 1 };
struct s2 g2 = { 2, 3, 4 };
struct s3 g3 = { 5, 6 };
struct s4 g4 = { 7, 8, 9 };
struct s5 g5 = { 10, 11, 12 };
struct s6 g6 = { 13., 14., 15. };
struct s7 g7 = { 16., 17., 18., 19 };

struct s1 l1[100];
struct s2 l2[100];
struct s3 l3[100];
struct s4 l4[100];
struct s5 l5[100];
struct s6 l6[100];
struct s7 l7[100];

int main() {
  l1[96] = g1;
  l2[96] = g2;
  l3[96] = g3;
  l4[96] = g4;
  l5[96] = g5;
  l6[96] = g6;
  l7[20] = g7;
  l7[96] = g7;

  return 0;
}
