.PHONY: all clean burn zip

TeXFLAGS := -p -b -q -c
R := R

all: paper.pdf zip Online

rExtra = .Rhistory .RHistory .RData .Rdata *.Rout
tExtra = *.log *.out *.toc *.aux

## variables that define similar collections of tables
## kurtTables = $(addprefix tables/kurtosistable,$(addsuffix .tex,Cauchy CauchyNaive Exponential ExponentialNaive Normal NormalNaive))
sizeTables = tables/size-cauchy-het.tex tables/size-cauchy-hom.tex tables/size-normal-het.tex tables/size-normal-hom.tex

clean:
	rm -f $(tExtra) $(rExtra) *~
	rm -f $(addprefix R/,$(rExtra) *~)
	rm -f $(addprefix empirics_var/,$(rExtra) *~)
	rm -f $(addprefix empirics_xc/,$(rExtra) *~)
	rm -f $(addprefix mc/,$(rExtra) *~)
	rm -f $(addprefix seminar/,$(tExtra) *~)
	rm -f $(addprefix test/,$(rExtra) *~)
	rm -f $(addprefix tex/,$(tExtra) *~)

burn: clean
	rm -f *.pdf
	rm -f mc/*.Rdata mc/*.RData

print: paper.pdf
	lpr $?
	touch $@

paper.pdf: paper.tex tables/empirics-growthTeX.tex tables/empirics-monetaryTeX.tex graphs/densityPlot.pdf $(sizeTables)
	texi2dvi $< $(TeXFLAGS)
%.pdf: %.tex
	$(R) CMD texi2dvi $< $(TeXFLAGS)
%.tex: %.Rnw
	$(R) CMD Sweave $<


## awkward code to avoid re-creating tables in parallel make
mc/makesizetable.Rdata: mc/makesizetable.R
	Rscript $< > ./$(basename $<).Rout
mc/makesizetable_print.Ran: mc/makesizetable.Rdata mc/makesizetable_print.R
	Rscript mc/makesizetable_print.R
	touch $@
$(sizeTables): mc/makesizetable_print.Ran
	touch $(sizeTables)

## awkward code to avoid re-creating pdfs in parallel make
graphs/densityPlot.pdf graphs/densityPlot-slide.pdf sizePlot.pdf: mc/correction2.Ran
	mkdir -P graphs
	Rscript mc/correction2.R
	touch $@

# Automatically create an archive file
archfile = calhoun-2010-ftest.tar.gz
zip: $(archfile)
$(archfile): $(filter-out .bzrignore seminar/% pics/% submissions/%, $(shell bzr ls -R -V --kind=file)) paper.pdf AllRefs.bib graphs/sizePlot.pdf graphs/densityPlot.pdf $(wildcard tables/*.tex)
	tar chzf $@ $^

# Put the archive file on my website
Online: $(archfile)
	scp $? gcalhoun@econ22.econ.iastate.edu:public_html/software
	touch $@