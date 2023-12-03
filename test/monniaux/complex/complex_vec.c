/*
compile with
ccomp -fstore-motion -funrollsingle 100
*/

#include <stdio.h>
#include <stdbool.h>
#include <stdlib.h>
#include <inttypes.h>

typedef double REAL;

typedef struct {
  REAL re, im;
} COMPLEX;

static inline void COMPLEX_zero(COMPLEX *r) {
  r->re = 0.; r->im = 0.;
}

static inline void COMPLEX_add(COMPLEX *r,
				      const COMPLEX *x,
				      const COMPLEX *y) {
  REAL re = x->re + y->re;
  REAL im = x->im + y->im;
  r->re = re;
  r->im = im;
}

static inline void COMPLEX_mul(COMPLEX *r,
				      const COMPLEX *x,
				      const COMPLEX *y) {
  REAL re = x->re * y->re - x->im * y->im;
  REAL im = x->im * y->re + x->re * y->im;
  r->re = re;
  r->im = im;
}

static inline void COMPLEX_conj(COMPLEX *r,
				const COMPLEX *x) {
  REAL re = x->re;
  REAL im = -x->im;
  r->re = re;
  r->im = im;
}

void COMPLEX_dotproduct(COMPLEX *r, int n, const COMPLEX *u, const COMPLEX *v) {
  COMPLEX s;
  COMPLEX_zero(&s);
  for(int i=0; i<n; i++) {
    COMPLEX c;
    COMPLEX_conj(&c, v+i);
    COMPLEX p;
    COMPLEX_mul(&p, u+i, &c);
    COMPLEX_add(&s, &s, &p);
  }
  *r = s;
}
