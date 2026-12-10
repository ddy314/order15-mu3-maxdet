.PHONY: verify paper lean clean

verify:
	python3 code/run_all.py

paper:
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error paper.tex
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error paper.tex

lean:
	cd lean && lake build && lake env lean Det15/Audit.lean

clean:
	rm -f paper/*.aux paper/*.log paper/*.out paper/*.toc paper/*.synctex.gz paper/*.pdf
	rm -rf code/bin
