PDF = tscert.pdf
TEX = main.tex
BIB = references.bib

.PHONY: all pdf clean arxiv

all: pdf

pdf: $(PDF)

$(PDF): $(TEX) $(BIB)
	latexmk -pdf -interaction=nonstopmode -halt-on-error $(TEX)
	cp main.pdf $(PDF)

arxiv: $(PDF)
	rm -f tscert-arxiv.tar.gz
	tar -czf tscert-arxiv.tar.gz main.tex main.bbl

clean:
	latexmk -C
	rm -f $(PDF) tscert-arxiv.tar.gz
