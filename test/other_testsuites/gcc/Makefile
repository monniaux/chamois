CCOMP=../../../ccomp -fall

CURL=curl

TARXZ=https://ftp.gnu.org/gnu/gcc/gcc-12.2.0/gcc-12.2.0.tar.xz

all: download
.PHONY: all

download: gcc.tar.xz
	tar --strip-components=4 --xz -xvf $< gcc-12.2.0/gcc/testsuite/gcc.c-torture/compile gcc-12.2.0/gcc/testsuite/gcc.c-torture/execute
.PHONY: download

gcc.tar.xz:
	$(CURL) -o $@ $(TARXZ)

COMPILE_BAD= $(addprefix compile/, $(file < compile_bad.lst) $(file < compile_syntax.lst) $(file < compile_toobig.lst))

COMPILE_ALL_CFILES= $(wildcard compile/*.c)

COMPILE_CFILES=$(filter-out $(COMPILE_BAD), $(COMPILE_ALL_CFILES))

COMPILE_SFILES=$(COMPILE_CFILES:.c=.s)

EXECUTE_BAD= $(addprefix execute/, $(file < execute_bad.lst) $(file < execute_syntax.lst))

EXECUTE_ALL_CFILES= $(wildcard execute/*.c)

EXECUTE_CFILES=$(filter-out $(EXECUTE_BAD), $(EXECUTE_ALL_CFILES))

EXECUTE_SFILES=$(EXECUTE_CFILES:.c=.s)

EXECUTE_EXEFILES=$(EXECUTE_CFILES:.c=.exe)

bad :
	@echo $(EXECUTE_BAD)
.PHONY: bad

cfiles:
	@echo $(EXECUTE_CFILES)
.PHONY: cfiles

sfiles:
	@echo $(EXECUTE_SFILES)
.PHONY: sfiles

compile_asm : $(COMPILE_SFILES)
.PHONY: compile_asm

execute_asm : $(EXECUTE_SFILES)
.PHONY: execute_asm

execute_exe: $(EXECUTE_EXEFILES)
.PHONY: execute_ext

%.s : %.c
	$(CCOMP) -S $< -o $@

%.exe : %.s
	$(CCOMP) $< -o $@ -lm

compile/20151204.s : compile/20151204.c
	$(CCOMP) -fall -fno-cse -fno-cse2 -fno-cse3 -dall -S $< -o $@ 
