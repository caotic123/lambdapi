#!/bin/bash
# Runs the why3 tactic, with the replay of the proof of CVC5, on the Agda
# examples, and prints one line per goal. Each goal of goals.lp,
# goals_builtins.lp and goals_map.lp is checked alone, since a goal that
# fails ends the check of its file; embed.lp is checked as it is.
# Before the goals, it checks the map stdlib_agda_map.lp (critical pairs
# that lambdapi reports) and its tests.
#
# Usage: tests/agda/run.sh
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
OUT="${OUT:-${TMPDIR:-/tmp}/lambdapi-agda}"

maps=("--map-dir=alethe:$ALETHE" "--map-dir=AgdaTheory:$here/AgdaTheory")
[ -n "$STDLIB" ] && maps+=("--map-dir=Stdlib:$STDLIB")

# [check FILE LOG MAP...] checks FILE and writes its log, without colours.
check() {
    local file="$1" log="$2"
    shift 2
    "$LAMBDAPI" check -v 1 --debug=h --experimental-smt-proofs \
        --carcara "$CARCARA" "${maps[@]}" "$@" "$file" 2>&1 \
        | sed 's/\x1b\[[0-9;]*m//g' > "$log"
}

# [outcome LOG N] prints the outcome of the N-th why3 call of LOG.
outcome() {
    awk -v n="$2" '
    /^\[carc\] .* translated \(/ { calls++; res[calls] = "translated" }
    /^checked with sucess/ { res[calls] = "checked" }
    /translation cannot be checked/ { res[calls] = "not checked" }
    /did not find a proof|is not of the form|Uncaught exception|no translation/ {
        msg = $0; sub(/^\[[^]]*\] */, "", msg); res[++calls] = "error: " msg
    }
    END { print (n in res ? res[n] : "not reached") }' "$1"
}

rm -rf "$OUT"
mkdir -p "$OUT"
printf 'package_name = agda_goals\nroot_path = agda_goals\n' \
    > "$OUT/lambdapi.pkg"

# The map: the unjoinable critical pairs that lambdapi reports when it adds
# the rules, then the tests of stdlib_agda_map_test.lp.
(cd "$here" && check stdlib_agda_map.lp "$OUT/map.log")
if grep -q '^End checking .*stdlib_agda_map.lp' "$OUT/map.log"; then
    printf '%-29s %s\n' stdlib_agda_map.lp \
        "checked, $(grep -c 'Unjoinable critical pair' "$OUT/map.log") unjoinable critical pairs"
else
    printf '%-29s %s\n' stdlib_agda_map.lp \
        "error: $(grep '^\[stdlib_agda_map' "$OUT/map.log" | tail -1)"
fi
(cd "$here" && check stdlib_agda_map_test.lp "$OUT/map_test.log")
if grep -q '^End checking .*stdlib_agda_map_test.lp' "$OUT/map_test.log"; then
    printf '%-29s %s\n' stdlib_agda_map_test.lp "checked"
else
    printf '%-29s %s\n' stdlib_agda_map_test.lp \
        "error: $(grep '^\[stdlib_agda_map_test' "$OUT/map_test.log" | tail -1)"
fi

for f in goals goals_builtins goals_map; do
    # One file per goal: what precedes the first goal, then the goal.
    awk -v dir="$OUT" -v f="$f" '
    /^opaque symbol / {
        n++; file = dir "/" f "_" $3 ".lp"; printf "%s", head > file
    }
    n == 0 { head = head $0 "\n"; next }
    { print > file }' "$here/$f.lp"
    for g in "$OUT/$f"_*.lp; do
        name="$(basename "$g" .lp)"
        check "$g" "$OUT/$name.log" "--map-dir=agda:$here"
        res="$(outcome "$OUT/$name.log" 1)"
        if [ "$f" = goals_map ]; then
            # The file also holds the Agda statement, closed by conversion.
            if grep -q "^End checking .*$name.lp" "$OUT/$name.log"; then
                res="$res, Agda statement closed"
            else
                res="$res, Agda statement not closed"
            fi
        fi
        printf '%-18s %-10s %s\n' "$f.lp" "${name#"$f"_}" "$res"
    done
done

# embed.lp: its why3 calls, then whether the whole file checks, that is,
# whether the proofs between the two logics hold and the theorems close the
# Agda statements.
(cd "$here" && check embed.lp "$OUT/embed.log")
n=0
for g in allMp_s andElim_s mt_s exMono_s; do
    n=$((n + 1))
    printf '%-18s %-10s %s\n' embed.lp "$g" "$(outcome "$OUT/embed.log" $n)"
done
if grep -q '^End checking .*embed.lp' "$OUT/embed.log"; then
    echo "embed.lp                      the theorems close the Agda statements"
else
    echo "embed.lp                      error: $(grep '^\[embed' "$OUT/embed.log" | tail -1)"
fi
echo "Logs: $OUT"
