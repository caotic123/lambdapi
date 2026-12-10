#!/bin/bash
# Benchmark of the why3 tactic, with the replay of the proof of CVC5, on
# lambdapi-zf: Isabelle/ZF ported to lambdapi, that is, first-order set
# theory in the logic of the Stdlib
# (https://github.com/ciaran-matthew-dunne/lambdapi-zf, commit 91e5260).
#
# Each statement ("opaque symbol", private or not) is tried alone. Its file
# is what precedes the statement in its module, with the proofs as they
# are, then the statement with "begin why3 end" as its proof. So the prover
# sees the statement, and none of the lemmas proved before it.
#
# Usage: tests/zf/run.sh [MODULE...]     e.g. tests/zf/run.sh upair pair
#        Without argument: every module of lambdapi-zf.
# Environment: the one of tests/reconstruction/run.sh (LAMBDAPI, CARCARA_DIR,
# CARCARA, ALETHE, STDLIB), and
#   ZF       the clone of lambdapi-zf (default: ~/Workspace/lambdapi-zf);
#   OUT      goal files, logs and results (default: $TMPDIR/lambdapi-zf);
#   TIMEOUT  seconds given to CVC5 for one statement (default: 5);
#   JOBS     statements checked at the same time (default: every processor).
# Output: the number of statements per outcome, then per module, and
# $OUT/results.tsv with one line per statement: module, number of the
# statement in the module, name, line in the module, seconds, outcome.
#
# Outcomes:
#   checked             CVC5 found a proof, Carcara translated it, and the
#                       translation checks, with no step admitted, and
#                       proves the statement as it is (the goal itself is
#                       still admitted by the tactic);
#   checked with holes  the translation checks, but some of its steps are
#                       admitted, or it proves the statement after the
#                       simplifications of Why3 (a "bridge" is needed);
#   not checked         the translation does not check;
#   not parsed          the translation is not read by lambdapi;
#   no translation      Carcara did not translate the proof;
#   no proof            CVC5 did not find a proof in TIMEOUT seconds;
#   error               the tactic stopped with another error;
#   killed              lambdapi did not end in TIMEOUT + 120 seconds.

set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../.." && pwd)"

LAMBDAPI="${LAMBDAPI:-$repo/_build/install/default/bin/lambdapi}"
CARCARA_DIR="${CARCARA_DIR:-$HOME/Workspace/carcara-lambdapi}"
CARCARA="${CARCARA:-$CARCARA_DIR/target/release/carcara}"
ALETHE="${ALETHE:-$CARCARA_DIR/alethe-lp}"
STDLIB="${STDLIB-$HOME/Workspace/lambdapi-stdlib}"
ZF="${ZF:-$HOME/Workspace/lambdapi-zf}"
OUT="${OUT:-${TMPDIR:-/tmp}/lambdapi-zf}"
TIMEOUT="${TIMEOUT:-5}"
JOBS="${JOBS:-$(nproc)}"
export LAMBDAPI CARCARA ALETHE STDLIB ZF OUT TIMEOUT

# [outcome LOG GOAL STATUS] prints the outcome of the why3 call of the file
# GOAL, from the log of its check and the exit status of lambdapi.
outcome() {
    if [ "$3" = 124 ]; then
        echo "killed"
        return
    fi
    awk -v goal="$2" '
    function first(k) { if (res == "") res = k }
    /^checked with sucess/ { first("checked") }
    # A step that the translated proof admits, and a premise or a result
    # that is not the one of the goal.
    /^\[[^]]*lambdapi_carcara_[^]]*proof\.lp:[^]]*\] axiom / { admitted++ }
    / bridge [^|]*: NEEDED/ { bridges++ }
    /translation cannot be checked: / {
        msg = $0; sub(/.*translation cannot be checked: */, "", msg)
        first("not checked: " msg)
    }
    /translation does not parse: / {
        msg = $0; sub(/.*translation does not parse: */, "", msg)
        first("not parsed: " msg)
    }
    /Carcara: no translation / {
        msg = $0; sub(/.*no translation \([^)]*\): */, "", msg)
        first("no translation: " msg)
    }
    /did not find a proof/ { first("no proof") }
    /^Uncaught exception/ { first("error: " $0) }
    # Another error of lambdapi at a position of the goal file.
    index($0, "[" goal ":") == 1 && $0 !~ /\] axiom / {
        msg = $0; sub(/^\[[^]]*\] */, "", msg)
        if (msg != "") first("error: " msg)
    }
    END {
        if (res == "checked" && admitted + bridges > 0)
            res = sprintf("checked with holes: %d admitted steps, %d bridges",
                          admitted, bridges)
        print (res == "" ? "error: no outcome in the log" : res)
    }' "$1"
}

# [one GOAL] checks the file GOAL and writes its log and its result.
one() {
    local goal="$1" name log start status ms
    name="$(basename "$goal" .lp)"
    log="$OUT/logs/$name.log"
    start=$(date +%s%N)
    timeout "$((TIMEOUT + 120))" "$LAMBDAPI" check -v 1 --debug=h \
        --experimental-smt-proofs --carcara "$CARCARA" \
        "--map-dir=alethe:$ALETHE" "--map-dir=ZF:$ZF" \
        ${STDLIB:+"--map-dir=Stdlib:$STDLIB"} "$goal" > "$log.raw" 2>&1
    status=$?
    ms=$(( ($(date +%s%N) - start) / 1000000 ))
    sed 's/\x1b\[[0-9;]*m//g' "$log.raw" > "$log"
    rm -f "$log.raw"
    printf '%s\t%d.%03d\t%s\n' "$name" $((ms / 1000)) $((ms % 1000)) \
        "$(outcome "$log" "$goal" "$status")" > "$OUT/res/$name"
}
export -f outcome one

if [ $# -gt 0 ]; then
    modules=("$@")
else
    modules=()
    for f in "$ZF"/*.lp; do modules+=("$(basename "$f" .lp)"); done
fi

rm -rf "$OUT"
mkdir -p "$OUT/goals" "$OUT/logs" "$OUT/res"
printf 'package_name = zf_goals\nroot_path = zf_goals\n' \
    > "$OUT/goals/lambdapi.pkg"

# The object files of lambdapi-zf, built one module after the other, so that
# the checks below, which run at the same time, only read them.
for f in "$ZF"/*.lp; do
    if ! "$LAMBDAPI" check -c -v 0 ${STDLIB:+"--map-dir=Stdlib:$STDLIB"} \
            "$f" > "$OUT/build.log" 2>&1; then
        echo "error: $f does not check (see $OUT/build.log)"
        exit 1
    fi
done

# One file per statement, and its line in $OUT/index.tsv: file, module,
# number, name, line. The statement is copied up to its first "≔".
for m in "${modules[@]}"; do
    awk -v dir="$OUT/goals" -v m="$m" -v index_file="$OUT/index.tsv" \
        -v cfg="prover \"CVC5\";\nprover_timeout $TIMEOUT;\n" '
    /^(private )?opaque symbol / {
        n++
        file = sprintf("%s/%s_%04d.lp", dir, m, n)
        printf "%s%s", head, cfg > file
        printf "%s_%04d\t%s\t%d\t%s\t%d\n", m, n, m, n, \
            ($1 == "private" ? $4 : $3), FNR >> index_file
        statement = 1
    }
    statement {
        i = index($0, "≔")
        if (i) {
            print substr($0, 1, i - 1) "≔ begin why3 end;" > file
            close(file)
            statement = 0
        } else print > file
    }
    { head = head $0 "\n" }' "$ZF/$m.lp"
done

total=$(wc -l < "$OUT/index.tsv")
echo "$total statements of ${#modules[@]} modules, $TIMEOUT s for CVC5," \
    "$JOBS at a time"
begin=$(date +%s)
cut -f1 "$OUT/index.tsv" | sed "s|^|$OUT/goals/|; s|\$|.lp|" \
    | xargs -P "$JOBS" -I{} bash -c 'one "$1"' _ {}
echo "done in $(( $(date +%s) - begin )) s"

# results.tsv: module, number, name, line, seconds, outcome.
cat "$OUT"/res/* | sort > "$OUT/res.tsv"
sort "$OUT/index.tsv" | join -t "$(printf '\t')" - "$OUT/res.tsv" \
    | cut -f2- > "$OUT/results.tsv"

echo
echo "Statements per outcome:"
cut -f6 "$OUT/results.tsv" | sed 's/:.*//' | sort | uniq -c | sort -rn

echo
echo "The most frequent messages:"
cut -f6 "$OUT/results.tsv" | grep ':' | cut -c1-100 | sort | uniq -c \
    | sort -rn | head -15

echo
echo "Per module (statements, checked, checked with holes, not checked," \
    "no proof, others):"
awk -F'\t' '
{ k = $6; sub(/:.*/, "", k); all[$1]++; c[$1, k]++ }
END {
    for (m in all) {
        o = all[m] - c[m, "checked"] - c[m, "checked with holes"] \
            - c[m, "not checked"] - c[m, "no proof"]
        printf "%-16s %4d %4d %4d %4d %4d %4d\n", m, all[m], \
            c[m, "checked"], c[m, "checked with holes"], \
            c[m, "not checked"], c[m, "no proof"], o
    }
}' "$OUT/results.tsv" | sort
echo
echo "Results: $OUT/results.tsv   Logs: $OUT/logs"
