CCOMP=/opt/CompCert/kvx-work/2022-11-09_5856abab/arm-eabihf/bin/ccomp -flooprotate 5
CC=arm-linux-gnueabihf-gcc

all: test_sum_arrays time_sum_arrays3 time_sum_arrays3o

.PHONY: all

test_sum_arrays: sum_arrays.s test_sum_arrays.c
	$(CC) -Wall $+ -static -o $@

time_sum_arrays3: sum_arrays.s time_sum_arrays.c ../clock.c
	$(CC) -DFN=sum_arrays3 -Wall $+ -static -o $@

time_sum_arrays3o: sum_arrays.s time_sum_arrays.c ../clock.c
	$(CC) -DFN=sum_arrays3o -Wall $+ -static -o $@

sum_arrays.s : sum_arrays.c
	$(CCOMP) -S sum_arrays.c
