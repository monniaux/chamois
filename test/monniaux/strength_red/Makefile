CCOMP=/opt/CompCert/kvx-work/2022-11-09_5856abab/arm-eabihf/bin/ccomp -flooprotate 5
CC=arm-linux-gnueabihf-gcc

test_sum_arrays: sum_arrays.s test_sum_arrays.c
	$(CC) -Wall sum_arrays.s test_sum_arrays.c -static -o test_sum_arrays

sum_arrays.s : sum_arrays.c
	$(CCOMP) -S sum_arrays.c
