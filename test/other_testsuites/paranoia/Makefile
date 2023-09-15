test:	paranoia.out
	@grep -B1 'Normal end of execution.' paranoia.out
.PHONY: test

clean:
	-rm -f paranoia.out paranoia
.PHONY: clean

paranoia:	paranoia.c
	../../../ccomp $(CCOMPOPTS) paranoia.c -o paranoia -stdlib ../../../runtime/ -lm

paranoia.out:	paranoia
	$(EXECUTE) ./paranoia  < paranoia_input.txt > $@ || rm $@
