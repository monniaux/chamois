CCOMP=../../../ccomp -fall

CURL=curl

TARXZ=https://ftp.gnu.org/gnu/gcc/gcc-12.2.0/gcc-12.2.0.tar.xz

all: download
.PHONY: all

download: gcc.tar.xz
	tar --xz -xvf $< gcc-12.2.0/gcc/testsuite/gcc.c-torture/compile
	mv gcc-12.2.0/gcc/testsuite/gcc.c-torture/compile compile
	rm -rf gcc
.PHONY: download

gcc.tar.xz:
	$(CURL) -o $@ $(TARXZ)

COMPILE_BAD= $(addprefix compile/, $(file < compile_bad.lst) $(file < compile_syntax.lst) $(file < compile_toobig.lst))

COMPILE_ALL_CFILES= $(wildcard compile/*.c)

COMPILE_CFILES=$(filter-out $(COMPILE_BAD), $(COMPILE_ALL_CFILES))

COMPILE_SFILES=$(COMPILE_CFILES:.c=.s)

bad :
	@echo $(COMPILE_BAD)
.PHONY: bad
cfiles:
	echo $(COMPILE_CFILES)
.PHONY: cfiles

test : $(COMPILE_SFILES)
.PHONY: test

%.s : %.c
	$(CCOMP) -S $< -o $@

compile/20151204.s : compile/20151204.c
	$(CCOMP) -fall -fno-cse -fno-cse2 -fno-cse3 -dall -S $< -o $@ 
