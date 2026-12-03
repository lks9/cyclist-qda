#!/bin/bash
# Regression tests of the QDA prover: each input file of examples/qda is
# proved, and the set of proved assertions is compared with the expected one
# (tests.txt: "file: name name ..."; an empty list means none is proved).
#
# Usage: run.sh [OUTDIR]
#   The full output of every file is kept in OUTDIR (default: results), with
#   a summary in OUTDIR/summary.txt and the times per file in OUTDIR/times.tsv
#   (wall clock, user and system CPU time in seconds; files run in parallel,
#   so the wall clock times depend on the load). Environment: CYCLIST (the executable),
#   JOBS (files run in parallel, default: number of cores), TIMEOUT (seconds
#   per file, default 300).
set -u
export LC_NUMERIC=C  # times with a decimal point
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
CYCLIST=${CYCLIST:-$root/_build/default/src/cli/cyclist.exe}
JOBS=${JOBS:-$(nproc 2>/dev/null || echo 1)}
TIMEOUT=${TIMEOUT:-300}
out=${1:-$here/results}
mkdir -p "$out"

one() {
  file=$1; expected=$2
  log="$out/$(echo "$file" | tr '/' '_' | sed 's/\.qda$//').log"
  TIMEFORMAT='%R	%U	%S'
  { time ( cd "$root/examples/qda" && timeout "$TIMEOUT" "$CYCLIST" qda prove "$file" > "$log" 2>&1 ) ; } 2> "$log.time"
  status=$?
  # a run that was stopped by the timeout is marked: its unproved
  # assertions were not refuted, the search was cut off
  note=""; [ "$status" = 124 ] && note=" (timeout)"
  got=$(sed -n 's/^\([A-Za-z_0-9]*\): PROVED$/\1/p' "$log" | sort | tr '\n' ' ' | sed 's/ $//')
  exp=$(echo "$expected" | tr ' ' '\n' | sed '/^$/d' | sort | tr '\n' ' ' | sed 's/ $//')
  res="$log.result"
  if [ "$got" = "$exp" ]; then echo "ok    $file$note" > "$res"
  else printf 'FAIL  %s%s\n      expected: %s\n      proved:   %s\n' "$file" "$note" "$exp" "$got" > "$res"; fi
  cat "$res"
}
export -f one
export out root CYCLIST TIMEOUT

grep -v '^\s*\(#\|$\)' "$here/tests.txt" \
  | while IFS=: read -r f e; do printf '%s\t%s\n' "$f" "$e"; done \
  | xargs -P "$JOBS" -d '\n' -I{} bash -c 'IFS=$'"'"'\t'"'"' read -r f e <<< "{}"; one "$f" "$e"' > /dev/null
# the summary in the order of tests.txt
grep -v '^\s*\(#\|$\)' "$here/tests.txt" | cut -d: -f1 \
  | while read -r f; do cat "$out/$(echo "$f" | tr '/' '_' | sed 's/\.qda$//').log.result"; done > "$out/summary.txt"
{
  printf 'file\twall\tuser\tsys\tresult\n'
  grep -v '^\s*\(#\|$\)' "$here/tests.txt" | cut -d: -f1 \
    | while read -r f; do
        base="$out/$(echo "$f" | tr '/' '_' | sed 's/\.qda$//').log"
        printf '%s\t%s\t%s\n' "$f" "$(tail -1 "$base.time")" "$(head -1 "$base.result" | sed 's/^\(ok\|FAIL\) *[^ ]*/\1/')"
      done
} > "$out/times.tsv"
cat "$out/summary.txt"
! grep -q '^FAIL' "$out/summary.txt"
