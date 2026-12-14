#!/bin/bash
# Regression tests of the QDA prover: each input file of examples/qda is
# proved, and the set of proved assertions is compared with the expected one
# (tests.txt: "file: name name ..."; an empty list means none is proved;
# limits that a file needs are set in the file, by options).
#
# Usage: run.sh [OUTDIR]
#   The full output of every file is kept in OUTDIR (default: results), with
#   a summary in OUTDIR/summary.txt and the times per file in OUTDIR/times.tsv
#   (wall clock, user and system CPU time in seconds; files run in parallel,
#   so the times depend on the load: JOBS=1 for exact ones). On a machine with
#   fast and slow cores the files run on the fast ones only; OUTDIR/run.txt
#   names the cores, the number of jobs and the options. Environment: CYCLIST (the executable),
#   JOBS (files run in parallel, default: number of
#   the cores used), TIMEOUT (seconds
#   per file, default: none), TESTS (the list of tests, default tests.txt),
#   PROVE_OPTS (options of cyclist qda prove for every file, default --stats).
set -u
export LC_NUMERIC=C  # times with a decimal point
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
CYCLIST=${CYCLIST:-$root/_build/default/src/cli/cyclist.exe}
PROVE_OPTS=${PROVE_OPTS---stats}

# the fast cores, as a list for taskset; empty if Linux reports no difference
fast_cores() {
  if [ -r /sys/devices/cpu_core/cpus ]; then cat /sys/devices/cpu_core/cpus  # Intel
  else
    # the cores of the largest capacity
    grep -H . /sys/devices/system/cpu/cpu[0-9]*/cpu_capacity 2>/dev/null \
      | sed 's|.*/cpu\([0-9]*\)/cpu_capacity:|\1 |' | sort -n \
      | awk '{ c[NR] = $1; v[NR] = $2; if ($2 > max) max = $2 }
             END { for (i = 1; i <= NR; i++) if (v[i] == max) { printf "%s%s", sep, c[i]; sep = "," } }'
  fi
}
cores=$(fast_cores)
pin=(env)  # no restriction
if [ -n "$cores" ] && taskset -c "$cores" true 2>/dev/null; then pin=(taskset -c "$cores"); else cores=all; fi
JOBS=${JOBS:-$("${pin[@]}" nproc 2>/dev/null || echo 1)}
TIMEOUT=${TIMEOUT:-0}  # 0: none
TESTS=${TESTS:-$here/tests.txt}
out=${1:-$here/results}
mkdir -p "$out"
{
  echo "jobs:           $JOBS"
  echo "run on cores:   $cores"
  echo "timeout (s):    $([ "$TIMEOUT" = 0 ] && echo none || echo "$TIMEOUT") per file"
  echo "prove options:  ${PROVE_OPTS:-none}"
} > "$out/run.txt"

# the log of a test file
logname() { echo "$out/$(echo "$1" | sed 's/ *$//; s/\.qda$//; s/\//_/g').log"; }
one() {
  file=$(echo "$1" | sed 's/ *$//'); expected=$2
  log=$(logname "$file")
  TIMEFORMAT='%R	%U	%S'
  # shellcheck disable=SC2086
  { time ( cd "$root/examples/qda" && timeout "$TIMEOUT" "$CYCLIST" qda prove ${PROVE_OPTS:-} "$file" > "$log" 2>&1 ) ; } 2> "$log.time"
  status=$?
  # a run that was stopped by the timeout is marked: its unproved
  # assertions were not refuted, the search was cut off
  # a run without a verdict otherwise is an error (e.g. of the parser, whose
  # exit status is 124, too), also where nothing is expected to be proved
  note=""; error=""
  if ! grep -qE '^(VERIFIED|FAILURE)' "$log"; then
    error=$(grep -m 1 '^cyclist: ' "$log")
    if [ -z "$error" ] && [ "$status" = 124 ] && [ "$TIMEOUT" != 0 ]; then note=" (timeout)"
    else error=${error:-no verdict, exit status $status}; fi
  fi
  got=$(sed -n 's/^\([A-Za-z_0-9]*\): PROVED\( (.*)\)\{0,1\}$/\1/p' "$log" | sort | tr '\n' ' ' | sed 's/ $//')
  exp=$(echo "$expected" | tr ' ' '\n' | sed '/^$/d' | sort | tr '\n' ' ' | sed 's/ $//')
  res="$log.result"
  if [ -n "$error" ]; then printf 'FAIL  %s (error)\n      %s\n' "$file" "$error" > "$res"
  elif [ "$got" = "$exp" ]; then echo "ok    $file$note" > "$res"
  else printf 'FAIL  %s%s\n      expected: %s\n      proved:   %s\n' "$file" "$note" "$exp" "$got" > "$res"; fi
  cat "$res"
}
export -f one logname
export out root CYCLIST TIMEOUT PROVE_OPTS

grep -v '^\s*\(#\|$\)' "$TESTS" \
  | while IFS=: read -r f e; do printf '%s\t%s\n' "$f" "$e"; done \
  | "${pin[@]}" xargs -P "$JOBS" -d '\n' -I{} bash -c 'IFS=$'"'"'\t'"'"' read -r f e <<< "{}"; one "$f" "$e"' > /dev/null
# the summary in the order of tests.txt
grep -v '^\s*\(#\|$\)' "$TESTS" | cut -d: -f1 \
  | while read -r f; do cat "$(logname "$f").result"; done > "$out/summary.txt"
{
  printf 'file\twall\tuser\tsys\tresult\n'
  grep -v '^\s*\(#\|$\)' "$TESTS" | cut -d: -f1 \
    | while read -r f; do
        base=$(logname "$f")
        printf '%s\t%s\t%s\n' "$f" "$(tail -1 "$base.time")" "$(head -1 "$base.result" | sed 's/^\(ok\|FAIL\) *[^ ]*/\1/')"
      done
} > "$out/times.tsv"
cat "$out/summary.txt"
! grep -q '^FAIL' "$out/summary.txt"
