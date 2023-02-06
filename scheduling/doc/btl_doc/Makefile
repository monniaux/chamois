LATEXMK = latexmk

MAIN = btl_doc

all: $(MAIN).tex
	$(LATEXMK) -pdf -use-make $<

clean:
	latexmk -C
	rm -f *.xml *.out *.log *.bbl *.blg *-blx.bib *.fdb_latexmk *.fsl *.lof *.lol *.lot *.toc **/*.aux
