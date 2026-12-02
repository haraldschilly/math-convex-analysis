#!/bin/bash
# Build the note: pdflatex, bibtex, pdflatex twice.
cd "$(dirname "$0")"
N=schilly-conservative-local-boundedness
pdflatex -interaction=nonstopmode $N.tex >run1.log 2>&1
bibtex $N >bibtex.log 2>&1
pdflatex -interaction=nonstopmode $N.tex >run2.log 2>&1
pdflatex -interaction=nonstopmode $N.tex >run3.log 2>&1
grep -n "^!" $N.log | head
grep -n "Overfull" $N.log
grep -n "undefined\|Warning" $N.log | grep -v "Font\|fontenc\|lmodern" | head -20
grep -i "warning" bibtex.log | head
grep "Output written" $N.log
