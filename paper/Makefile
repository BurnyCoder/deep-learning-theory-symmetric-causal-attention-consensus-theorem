# The PDF figure is checked in, so building the paper only needs pdfLaTeX.
.PHONY: all paper source figure clean
all: paper
paper: causal-attention.tex spacing.pdf
	pdflatex -halt-on-error -file-line-error -interaction=nonstopmode causal-attention.tex
	pdflatex -halt-on-error -file-line-error -interaction=nonstopmode causal-attention.tex
	pdflatex -halt-on-error -file-line-error -interaction=nonstopmode causal-attention.tex
	! grep -Eq '(^LaTeX Warning|^Package .* Warning|Overfull|Missing character)' causal-attention.log

# GNU tar with fixed metadata. Neither build products nor local paths are included.
source: causal-attention.tex spacing.pdf
	mkdir -p ../archive
	tar --format=ustar --mtime=@1797811200 --owner=0 --group=0 --numeric-owner --mode=644 -cf causal-attention-source.tar $^
	gzip -n -f causal-attention-source.tar
	mv causal-attention-source.tar.gz ../archive/

figure:
	python3 ../experiments/plot_spacing.py

clean:
	rm -f causal-attention.aux causal-attention.log causal-attention.out causal-attention-source.tar
