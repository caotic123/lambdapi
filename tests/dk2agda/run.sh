#!/bin/bash
# Runs the why3 tactic, with the replay of the proof of CVC5, on why3.lp, and
# prints one line per goal. Each goal is checked alone, since a goal that
# fails ends the check of its file.
#
# Usage: tests/dk2agda/run.sh
# Environment: the one of tests/reconstruction/run.sh (LAMBDAPI, CARCARA_DIR,
# CARCARA, ALETHE, STDLIB), and OUT for the logs. After a rebuild of
# lambdapi, run tests/reconstruction/run.sh first: it removes the object
# files of the libraries that the new binary cannot load.

set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../.." && pwd)"

LAMBDAPI="${LAMBDAPI:-$repo/_build/install/default/bin/lambdapi}"
CARCARA_DIR="${CARCARA_DIR:-$HOME/Workspace/carcara-lambdapi}"
CARCARA="${CARCARA:-$CARCARA_DIR/target/release/carcara}"
ALETHE="${ALETHE:-$CARCARA_DIR/alethe-lp}"
STDLIB="${STDLIB-$HOME/Workspace/lambdapi-stdlib}"
OUT="${OUT:-${TMPDIR:-/tmp}/lambdapi-dk2agda}"

maps=("--map-dir=alethe:$ALETHE" "--map-dir=tests:$repo/tests")
[ -n "$STDLIB" ] && maps+=("--map-dir=Stdlib:$STDLIB")

# [check FILE LOG] checks FILE and writes its log, without colours.
check() {
    "$LAMBDAPI" check -v 1 --debug=h --experimental-smt-proofs \
        --carcara "$CARCARA" "${maps[@]}" "$1" 2>&1 \
        | sed 's/\x1b\[[0-9;]*m//g' > "$2"
}

# [outcome LOG] prints the outcome of the first why3 call of LOG.
outcome() {
    awk '
    /^\[carc\] .* translated \(/ { calls++; res[calls] = "translated" }
    /^checked with sucess/ { res[calls] = "checked" }
    /translation cannot be checked/ { res[calls] = "not checked" }
    /did not find a proof|is not of the form|Uncaught exception|no translation/ {
        msg = $0; sub(/^\[[^]]*\] */, "", msg); res[++calls] = "error: " msg
    }
    END { print (1 in res ? res[1] : "not reached") }' "$1"
}

rm -rf "$OUT"
mkdir -p "$OUT"
printf 'package_name = dk2agda_goals\nroot_path = dk2agda_goals\n' \
    > "$OUT/lambdapi.pkg"

# One file per goal: what precedes the first goal, then the goal.
awk -v dir="$OUT" '
/^opaque symbol / {
    n++; file = dir "/why3_" $3 ".lp"; printf "%s", head > file
}
n == 0 { head = head $0 "\n"; next }
{ print > file }' "$here/why3.lp"
for g in "$OUT"/why3_*.lp; do
    name="$(basename "$g" .lp)"
    check "$g" "$OUT/$name.log"
    printf '%-10s %-16s %s\n' why3.lp "${name#why3_}" \
        "$(outcome "$OUT/$name.log")"
done
echo "Logs: $OUT"
