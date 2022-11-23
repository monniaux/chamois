SFILES= siphash_ccomp.s siphash_ccomp_noprepass.s \
	siphash_gcc_O0.s siphash_gcc_O1.s siphash_gcc_O2.s \
	siphash_clang_O0.s siphash_clang_O1.s siphash_clang_O2.s

all:	$(SFILES)

clean:
	-rm -f $(SFILES) test_siphash
.PHONY: clean

#CCOMP= /opt/CompCert/kvx-work/2022-11-12_632a63c6/armv7r-eabihf/bin/ccomp -mthumb -dall
CCOMP= ../../../ccomp -stdlib ../../../runtime -mthumb -dall
siphash_ccomp.s: siphash24.c
	$(CCOMP) -S $+ -DSIPHASH=siphash_ccomp -o $@
#	no longer needed since upstream 1d14f7a8
#	$(CCOMP) -S $+ -DSIPHASH=siphash_ccomp -o $@.zz
#	echo "	.eabi_attribute 28, 1" > $@
#	cat $@.zz >> $@

siphash_ccomp_noprepass.s: siphash24.c
	$(CCOMP) -S $+ -DSIPHASH=siphash_ccomp_noprepass -fno-prepass -o $@
#	no longer needed since upstream 1d14f7a8
#	$(CCOMP) -S $+ -DSIPHASH=siphash_ccomp_noprepass -fno-prepass -o $@.zz
#	echo "	.eabi_attribute 28, 1" > $@
#	cat $@.zz >> $@

GCC=arm-linux-gnueabihf-gcc -mcpu=cortex-r5 -Wall -Werror -mthumb -fno-stack-protector
#GCC=arm-linux-gnueabihf-gcc -Wall -Werror -static 

CLANG=clang --target=arm -mfloat-abi=hard -mcpu=cortex-r5 -Wall -Werror -mthumb -fno-stack-protector

siphash_gcc_O0.s: siphash24.c
	$(GCC) -S $+ -O0 -DSIPHASH=siphash_gcc_O0 -o $@

siphash_gcc_O1.s: siphash24.c
	$(GCC) -S $+ -O1 -DSIPHASH=siphash_gcc_O1 -o $@

siphash_gcc_O2.s: siphash24.c
	$(GCC) -S $+ -O2 -DSIPHASH=siphash_gcc_O2 -o $@

siphash_clang_O0.s: siphash24.c
	$(CLANG) -S $+ -O0 -DSIPHASH=siphash_clang_O0 -o $@

siphash_clang_O1.s: siphash24.c
	$(CLANG) -S $+ -O1 -DSIPHASH=siphash_clang_O1 -o $@

siphash_clang_O2.s: siphash24.c
	$(CLANG) -S $+ -O2 -DSIPHASH=siphash_clang_O2 -o $@

test_siphash: main.c $(SFILES)
	$(GCC) $+ -o $@

