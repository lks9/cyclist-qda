# Regression tests of the QDA prover (examples/qda); see run.sh. The target
# archive runs them and packs the results with a description of the machine
# into qda-results-<date>.tar.gz in the root of the repository.

.PHONY: all archive cases

all:
	./run.sh

archive:
	./archive.sh

cases:
	@grep -v '^\s*\(#\|$$\)' tests.txt | cut -d: -f1 | while read -r f; do \
		printf '%s\t' "qda-$${f%.qda}" "examples/qda" qda prove "$$f"; echo; done
