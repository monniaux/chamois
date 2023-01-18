/* Optimized using the load-store alias analysis. */
void test5(int* p) {
	int src[100];
	for (int i = 0; i < 100; ++i)
		*p = src[i];
}
