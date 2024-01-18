CCG=ccg/ccg
CCGFLAGS=--no-omitted-operand-conditional --max-functions 4 --max-block-nesting 4

TARGET_CCOMP=../../../ccomp

MAX=1000
PREFIX=ran%06.f

# CCOMPOPTS=-Wl,--defsym=USER_STACK_SIZE=0x80000
CCOMPFLAGS+= -stdlib ../../../runtime -fno-cse3

TESTS_C=$(shell seq --format $(PREFIX)/source.c 1 $(MAX))
TESTS_CCOMP_TARGET_S=$(TESTS_C:.c=.ccomp.target.s)

all: tests_s

$(TESTS_C) : ccg/ccg

tests_c: $(TESTS_C)

tests_s: $(TESTS_CCOMP_TARGET_S)

%.ccomp.target.s %.ccomp.target.log : %.c
	$(TARGET_CCOMP) $(INCLUDES) $(CCOMPFLAGS) $(CCOMPOPTS) -S -o $@ $< > $*.ccomp.target.log  2>&1

ran%/source.c:
	mkdir -p ran$*
	$(CCG) $(CCGFLAGS) --seed $* > ran$*/source.c

ccg/ccg:
	git clone https://github.com/Mrktn/ccg.git
	cd ccg && git checkout 108f4304f9b2f187173a44749b56b3eb64dd4590 && $(MAKE) CC=cc
