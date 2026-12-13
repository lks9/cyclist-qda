#!/bin/bash
# Run the QDA tests and pack their results into a tar.gz archive together
# with a description of the machine (CPU, memory, operating system, versions
# of OCaml and Z3, the git commit, the limits) and the times per file
# (results/times.tsv). The archive names only what the times depend on: not
# the user, the exact kernel or the security state of the processor.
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

start=$(date -u +%s)
"$here/run.sh" "$dir/results"; status=$?
end=$(date -u +%s)

{
  echo "date (UTC):     $(date -u)"
  echo "wall time (s):  $((end - start))"
  cat "$dir/results/run.txt"
  echo "limits:         the defaults of cyclist qda prove, unless the file sets options"
  echo "tests passed:   $([ $status -eq 0 ] && echo yes || echo no)"
  echo "git commit:     $(git -C "$root" rev-parse HEAD 2>/dev/null)$(git -C "$root" diff --quiet 2>/dev/null || echo ' (modified)')"
  echo "kernel:         $(uname -s) $(uname -r | cut -d. -f1,2) $(uname -m)"
  [ -r /etc/os-release ] && echo "os:             $(. /etc/os-release; echo "$PRETTY_NAME")"
  echo "cpu:            $(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | sort -u | paste -sd ', ')"
  echo "cores:          $(nproc 2>/dev/null)"
  echo "memory:         $(free -h 2>/dev/null | awk '/^Mem:/{print $2}')"
  echo "ocaml:          $(ocamlfind ocamlopt -version 2>/dev/null || ocaml -version 2>/dev/null)"
  echo "z3:             $(z3 --version 2>/dev/null)"
} > "$dir/machine.txt"
LC_ALL=C lscpu 2>/dev/null \
  | grep -E '^(Architecture|CPU\(s\)|Model name|Thread\(s\) per core|Core\(s\) per (socket|cluster)|Socket\(s\)|CPU (max|min) MHz|L[0-9][a-z]* cache):' \
  > "$dir/lscpu.txt"

# without the name of the user
if tar --version 2>/dev/null | grep -q GNU; then owner=(--owner=0 --group=0 --numeric-owner)
else owner=(--uid 0 --gid 0 --uname "" --gname ""); fi
tar -C "$tmp" "${owner[@]}" -czf "$archive" "$name"
rm -rf "$tmp"
echo "results: $archive"
exit $status
