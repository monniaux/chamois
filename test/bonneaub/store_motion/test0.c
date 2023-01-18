/* Optimized into:
i = 0;	 
if (n > 0) {
	h = i;
	i = 1;
	while (i < n) {
		h = i;
		++i;
	}
	*p = h;
}
 */
void test0(unsigned n, unsigned *p) {
	for (unsigned i = 0; i < n; ++i)
		*p = i;
}
