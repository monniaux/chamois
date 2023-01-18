CCOMP:=../../../ccomp
CCOMPOPTS:=-funrollsingle 50 -fstore-motion -fstore-motion-alias-abs 2 $(CCOMPOPTS)

%.s:%.c $(CCOMP)
	$(CCOMP) -S $(CCOMPOPTS) $<

clean:
	rm -f *.s

.PHONY: clean
