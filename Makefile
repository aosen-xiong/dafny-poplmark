DAFNY ?= dafny
PYTHON ?= python3
SOURCES := $(wildcard src/*.dfy)
ARCHIVE ?= build/challenge-03.zip

.PHONY: verify manual cli test benchmark
verify:
	$(DAFNY) verify $(SOURCES)

manual:
	$(DAFNY) verify --manual-lemma-induction $(SOURCES)

cli: build/popl-py/Part3.py

build/popl-py/Part3.py: $(SOURCES)
	mkdir -p build
	$(DAFNY) translate py --include-runtime --verify-included-files -o build/popl src/Part3.dfy

test: cli
	$(PYTHON) -m unittest -v test_popl

build/challenge-03.zip:
	mkdir -p build
	curl -fsSL https://www.engineering.upenn.edu/~plclub/poplmark/challenge-03.zip -o $@.tmp
	mv $@.tmp $@

benchmark: cli $(ARCHIVE)
	$(PYTHON) benchmark.py $(ARCHIVE)
