void test1(unsigned n, unsigned *p0, unsigned *p1) {
	for (unsigned i = 0; i < n; ++i) {
		*p0 = i;
		*p1 = i;
	}
}
