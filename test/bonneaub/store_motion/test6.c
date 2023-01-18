/* Optimized using the store-store alias analysis. */
void test6(int *p) {
	int dst[100];
	for (int i = 0; i < 100; ++i) {
		*p = i;
		dst[i] = i;
	}
}
