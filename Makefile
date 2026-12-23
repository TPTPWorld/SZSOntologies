# Targets for the SZS_Ontologies repository.  Needs isabelle on PATH; pdf
# also needs pdflatex with ulem and txfonts.

ISABELLE ?= /Users/geoff/MyApplications/TPTPWorld/Isabelle2025-2.app/bin/isabelle
OUT := $(CURDIR)/output

# The last "% vX.Y.Z - ..." line of the changelog in the BNF header.
VERSION = $(shell sed -n 's/^% \(v[0-9][0-9.]*\) - .*/\1/p' BNF/SZSOntology.bnf | tail -n 1)

.PHONY: build pdf version problems relations atp clean

build:
	$(ISABELLE) build -D .

pdf: build
	$(ISABELLE) document -d . -P $(OUT) SZS_Ontologies
	@echo "$(OUT)/document.pdf"

# Writes the BNF's version into SZS_TPTP.thy and re-exports Problems/.
version:
	test -n "$(VERSION)"
	sed -i.bak 's/SZS Ontologies v[0-9.]*[0-9]\./SZS Ontologies $(VERSION)./' SZS_Ontologies/SZS_TPTP.thy
	rm SZS_Ontologies/SZS_TPTP.thy.bak
	$(MAKE) problems

# Problems/ is committed; CI fails if it differs from this export.
problems: build
	rm -rf Problems
	$(ISABELLE) export -d . -n -p 1 -O Problems -x 'SZS_Ontologies.SZS_Export:T*/*' SZS_Ontologies

# Relations/ is committed; CI fails if it differs from this export.
relations: build
	rm -rf Relations
	$(ISABELLE) export -d . -n -p 1 -O . -x 'SZS_Ontologies.SZS_Export:Relations/*' SZS_Ontologies

# E and Vampire on TF0, Zipperposition and Vampire on TH0, all bundled
# with Isabelle.  Every verdict must equal the file's "% Status" line.
atp: E := $(shell $(ISABELLE) getenv -b E_HOME)/eprover
atp: V := $(shell $(ISABELLE) getenv -b VAMPIRE_HOME)/vampire
atp: Z := $(shell $(ISABELLE) getenv -b ZIPPERPOSITION_HOME)/zipperposition
atp:
	@fail=0; \
	szs() { grep -m1 -o 'SZS status [A-Za-z]*' | sed 's/SZS status //'; }; \
	for f in Problems/TF0/*.p; do \
	  want=$$(grep -m1 '^% Status' $$f | sed 's/.*: *//'); \
	  e=$$($(E) --auto --silent --cpu-limit=60 $$f 2>&1 | szs); \
	  v=$$($(V) --mode casc -t 60 $$f 2>&1 | szs); \
	  echo "$$f E=$$e Vampire=$$v"; \
	  [ "$$e" = "$$want" ] && [ "$$v" = "$$want" ] || fail=1; \
	done; \
	for f in Problems/TH0/*.p; do \
	  want=$$(grep -m1 '^% Status' $$f | sed 's/.*: *//'); \
	  z=$$($(Z) -o none --timeout 60 $$f 2>&1 | szs); \
	  v=$$($(V) --mode casc -t 60 $$f 2>&1 | szs); \
	  echo "$$f Zipperposition=$$z Vampire=$$v"; \
	  [ "$$z" = "$$want" ] && [ "$$v" = "$$want" ] || fail=1; \
	done; \
	exit $$fail

clean:
	rm -rf output export
