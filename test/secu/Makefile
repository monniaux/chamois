include ../../Makefile.config

CCOMP=../../ccomp
CCOMPFLAGS=$(CCOMPOPTS) -O0 -stdlib ../../runtime -dasm

all: \
	test1.load.exe test2.load.exe \
	test1.cfc.exe test2.cfc.exe verify_pin.exe verify_pin_2.exe \
	test1.ipcfc.exe test2.ipcfc.exe

%.load.exe: %.load.c
	$(CCOMP) $(CCOMPFLAGS) -fsecu-dup-loads -o $@ $^

%.ipcfc.exe: %.ipcfc.c
	$(CCOMP) $(CCOMPFLAGS) -fsecu-ip-cfc -ffunction-sections -o $@ $^

%.exe: %.c
	$(CCOMP) $(CCOMPFLAGS) -o $@ $^

clean:
	rm -rf *.rtl.* *.o *.s *.exe

.PHONY: clean all
