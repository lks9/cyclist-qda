# Regression tests of the QDA prover (examples/qda); see run.sh. The target
# archive builds the prover, runs them and packs the results with a
# description of the machine into
# cyclist-qda-results-<architecture>-<os>-<commit>-j<N>.tar.gz in the root of the
# repository.

.PHONY: all archive cases

all:
	./run.sh

archive:
	./archive.sh

cases:
	@grep -v '^\s*\(#\|$$\)' tests.txt | cut -d: -f1 | while read -r f o; do \
		printf '%s\t' "qda-$${f%.qda.md}$$(echo " $$o" | sed 's/ *$$//; s/ --*/-/g')" "examples/qda" qda prove $$o "$$f"; echo; done
