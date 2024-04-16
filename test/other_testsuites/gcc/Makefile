TAR=tar
CCOMP=../../../ccomp -stdlib ../../../runtime -fall -U __SIZEOF_INT128__ $(CCOMPOPTS)
EXECUTE=

CURL=curl

#TARXZ=https://ftp.gnu.org/gnu/gcc/gcc-12.2.0/gcc-12.2.0.tar.xz
TARXZ=https://ftp.lip6.fr/pub/gcc/releases/gcc-12.2.0/gcc-12.2.0.tar.xz

all: download
.PHONY: all

download: gcc.tar.xz
	$(TAR) --strip-components=4 --xz -xf $< gcc-12.2.0/gcc/testsuite/gcc.c-torture/compile gcc-12.2.0/gcc/testsuite/gcc.c-torture/execute
.PHONY: download

gcc.tar.xz.sig:
	$(CURL) -o $@ $(TARXZ).sig

gcc.tar.xz: gcc.tar.xz.sig
	$(CURL) -o $@ $(TARXZ)
#	gpg --verify-files $@.sig

COMPILE_WRONG+= 20050622-1.c # arm

COMPILE_BAD= $(addprefix compile/, $(COMPILE_WRONG) $(file < compile_bad.lst) $(file < compile_bad_manual.lst) $(file < compile_syntax.lst) $(file < compile_toobig.lst))

COMPILE_ALL_CFILES= $(wildcard compile/*.c)

COMPILE_CFILES=$(filter-out $(COMPILE_BAD), $(COMPILE_ALL_CFILES))

COMPILE_SFILES=$(COMPILE_CFILES:.c=.s)

# The programs that currently don't work with CompCert
#EXECUTE_WRONG= 20050929-1.c # compile bug, official CompCert bug #471 (fixed 800017c36c15774bdcc7dc5b318fa9606caa4170)
EXECUTE_WRONG+= wchar_t-1.c # aarch64? official CompCert bug #475
#EXECUTE_CRASH= 20030714-1.out # official CompCert bug #472 (fixed 3845996aa69a8386d438265add80b5b66116eeaa)
#EXECUTE_CRASH+= stdarg-2.out # official CompCert bug #473 (fixed 3ebc2e9bd947aa213f2bc5eaf19fe9ffc8f9b5ca)
#EXECUTE_CRASH+= va-arg-21.out # official CompCert bug #474 (fixed 800017c36c15774bdcc7dc5b318fa9606caa4170)

EXECUTE_BAD= $(addprefix execute/, $(EXECUTE_WRONG) $(file < execute_bad.lst) $(file < execute_bad_manual.lst) $(file < execute_syntax.lst) $(file < execute_toobig.lst))

EXECUTE_ALL_CFILES= $(wildcard execute/*.c)

EXECUTE_CFILES=$(filter-out $(EXECUTE_BAD), $(EXECUTE_ALL_CFILES))

EXECUTE_SFILES=$(EXECUTE_CFILES:.c=.s)

EXECUTE_EXEFILES=$(EXECUTE_CFILES:.c=.exe)

EXECUTE_OUTFILES=$(filter-out $(addprefix execute/, $(EXECUTE_CRASH)), $(EXECUTE_CFILES:.c=.out))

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

compile_test : compile_asm
.PHONY: compile_test

execute_asm : $(EXECUTE_SFILES)
.PHONY: execute_asm

execute_exe: $(EXECUTE_EXEFILES)
.PHONY: execute_ext

execute_out: $(EXECUTE_OUTFILES)
.PHONY: execute_out

execute_test: execute_asm execute_out
.PHONY: execute_test

test: compile_test execute_test
.PHONY: test

clean:
	-rm -rf compile execute
.PHONY: clean

%.s : %.c
	$(CCOMP) -S $< -o $@

%.exe : %.s
	$(CCOMP) $< -o $@ -lm

%.out %.err : %.exe
	if ! $(EXECUTE) ./$< >$*.out 2>$*.err ; then rm $*.out $*.err ; fi 

compile/20151204.s : compile/20151204.c
	$(CCOMP) -fall -fno-cse -fno-cse2 -fno-cse3 -fno-prepass -fno-postpass -S $< -o $@ 
