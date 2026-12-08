#!/bin/bash
# Run the QDA tests and pack their results into a tar.gz archive together
# with a description of the machine (CPU, memory, operating system, versions
# of OCaml and Z3, the git commit, the depth bound) and the times per file
# (results/times.tsv). The run prints statistics (cyclist qda prove --stats,
# by PROVE_OPTS unless set otherwise) at the end of every log. lscpu.txt leaves out the
# Vulnerability lines of lscpu (the mitigation state of the machine).
# Usage: archive.sh [ARCHIVE.tar.gz]
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
stamp=$(date -u +%Y%m%dT%H%M%SZ)
name=qda-results-$stamp
archive=${1:-$root/$name.tar.gz}
tmp=$(mktemp -d)
dir=$tmp/$name
mkdir -p "$dir"
export PROVE_OPTS=${PROVE_OPTS---stats}

start=$(date -u +%s)
"$here/run.sh" "$dir/results"; status=$?
end=$(date -u +%s)

{
  echo "date (UTC):     $(date -u)"
  echo "wall time (s):  $((end - start))"
  echo "jobs:           ${JOBS:-$(nproc 2>/dev/null || echo 1)}"
  echo "timeout (s):    ${TIMEOUT:-300} per file"
  echo "bounds:         the defaults of cyclist qda prove, unless tests.txt gives options"
  echo "prove options:  ${PROVE_OPTS:-none}"
  echo "tests passed:   $([ $status -eq 0 ] && echo yes || echo no)"
  echo "git commit:     $(git -C "$root" rev-parse HEAD 2>/dev/null)$(git -C "$root" diff --quiet 2>/dev/null || echo ' (modified)')"
  echo "kernel:         $(uname -srvm)"
  [ -r /etc/os-release ] && echo "os:             $(. /etc/os-release; echo "$PRETTY_NAME")"
  echo "cpu:            $(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | sort -u | paste -sd ', ')"
  echo "cores:          $(nproc 2>/dev/null)"
  echo "memory:         $(free -h 2>/dev/null | awk '/^Mem:/{print $2}')"
  echo "ocaml:          $(ocamlfind ocamlopt -version 2>/dev/null || ocaml -version 2>/dev/null)"
  echo "z3:             $(z3 --version 2>/dev/null)"
} > "$dir/machine.txt"
lscpu 2>/dev/null | grep -v '^Vulnerability' > "$dir/lscpu.txt"

tar -C "$tmp" -czf "$archive" "$name"
rm -rf "$tmp"
echo "results: $archive"
exit $status
