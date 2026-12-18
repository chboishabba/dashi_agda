#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cxx=${CXX:-g++}
"$cxx" -std=c++20 -O2 -Wall -Wextra -Werror check_tape_checkpoint.cpp -o "$work/check"
"$cxx" -std=c++20 -O2 -Wall -Wextra -Werror hf_run.cpp -o "$work/hf_run"
mkdir "$work/referee"
timeout 90s "$work/check" "$work/referee"
# One tape row, all three symbols: write +1, move right, return to row 0.
printf '1 1 0 2 2 1 0 2 2 1 0 2 2 0 0 1 0\n' > "$work/tape.seed"
# Two compiled FRACTRAN rules: grow A, return to boundary.
printf '2 0 0 0 1 1 0 0 1 0 0 0 0 0 0\n' > "$work/frac.seed"
printf '0 0 0 0 0\n' > "$work/stop.seed"
run() { timeout 90s "$work/hf_run" "$@"; }
for kind in tape frac; do
    run init "$kind" "$work/$kind.hf" "$work/$kind.seed"
    run resume "$kind" "$work/$kind.hf" 127
    run resume "$kind" "$work/$kind.hf" 897
    run verify "$kind" "$work/$kind.hf" | grep -F '"observation_clock":1024,"status":"live_prefix"'
done
run init frac "$work/stop.hf" "$work/stop.seed"
run resume frac "$work/stop.hf" 10 | grep -F '"observation_clock":1,"status":"halted"'
run resume frac "$work/stop.hf" 20 | grep -F '"observation_clock":1,"status":"halted","added":0'
if run verify tape "$work/frac.hf"; then exit 1; fi
cp "$work/frac.hf" "$work/bad.hf"
printf ' junk\n' >> "$work/bad.hf"
if run verify frac "$work/bad.hf"; then exit 1; fi
wc -c "$work/tape.hf" "$work/frac.hf"
