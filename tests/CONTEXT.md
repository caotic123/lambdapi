# Context: the why3 pipeline on other logics and on lambdapi-zf

Written on 2026-12-10. It records the work done after
`tests/reconstruction`: what `tests/agda`, `tests/dk2agda` and `tests/zf`
hold, how to run them, what they give today, what was decided and what is
open. Every number below comes from a run of that day.

The pipeline and the setup (lambdapi, CVC5 1.4.2, Carcara with its two
fixes, the pinned Stdlib) are described in `tests/reconstruction/README.md`.
The three runners here take the same environment variables as
`tests/reconstruction/run.sh`.

## State of the repository

- Branch `reconstruction-carcara`, at eb194a0c, the same commit as
  `origin/reconstruction-carcara`.
- `tests/agda/`, `tests/dk2agda/`, `tests/zf/` and this file are not
  tracked by git. Nothing is committed.
- No file of `src/` was changed by this work.

## How to read an outcome

`checked` means that the log has `checked with sucess`: the translation of
the proof of CVC5, once lifted, type-checks in the current file. In every
case the tactic still admits the goal.

A checked translation can have two kinds of holes, both visible in the log
(`--debug=h`):

| line of the log | meaning |
|---|---|
| `[/tmp/lambdapi_carcara_…/proof.lp:L:C] axiom _axN: …` | a step that the translation admits |
| `… bridge premise aN: NEEDED \| have: T \| need: U` | a hypothesis of the goal is not the assumption of the proof: a term of type `T → U` is missing |
| `… bridge result: NEEDED \| have: T \| need: U` | the same for the result |

`tests/zf/run.sh` reports them as `checked with holes`.
`tests/agda/run.sh` and `tests/dk2agda/run.sh` print `checked` for both
cases: the holes are given below, counted from the logs.

## `tests/agda`: goals in the encoding of Agda2Dedukti

Question: can the why3 tactic prove a statement written in the logic of an
Agda file, and how does the proof of CVC5, which is about the logic of the
Stdlib, close it?

    tests/agda/run.sh        # 13 seconds; logs in $OUT (default $TMPDIR/lambdapi-agda)

| file | what it is |
|---|---|
| `logic.agda` | the logic (`False`, `True`, `And`, `Or`, `Not`, `Ex` in `Prop`), the functions that eliminate each data type, and nine postulated statements |
| `logic.lp` | its translation, written by hand after the printer of Agda2Dedukti. One difference: the five `TYPE__*` symbols are not `constant` (needed by `stdlib_agda_map.lp` only) |
| `AgdaTheory/` | the theory files of Agda2Dedukti (commit 0ca02ac); `set` is written `{|set|}` |
| `goals.lp` | the nine statements as Agda2Dedukti prints them, each one a goal |
| `why3_map.lp`, `goals_builtins.lp` | approach 1: the builtins of the tactic declared on the Agda encoding, and the statements written with them |
| `stdlib_agda_map.lp`, `stdlib_agda_map_test.lp`, `goals_map.lp` | approach 2: rewriting rules that make an Agda statement convertible with its reading in the Stdlib |
| `embed.lp` | approach 3: proofs between the two logics, written by hand for four statements |
| `stdlib_agda_coerce.lp` | approach 3 in the form the tactic can use: `rule` on a function `read`, and `coerce_rule` for the proofs |

Outcomes:

| file | outcome |
|---|---|
| `stdlib_agda_map.lp` | checked, 0 unjoinable critical pairs |
| `stdlib_agda_map_test.lp` | checked (the seven critical pairs are joinable; the rules of the Stdlib hold for the data types of Agda) |
| `goals.lp` | 9 errors: `The goal is not of the form [Prf' _]` |
| `goals_builtins.lp` | 5 checked (id, mp, andElim, orIntro, mt), each with 1 bridge; CVC5 finds no proof for allMp, inst, exIntro, exMono |
| `goals_map.lp` | 9 checked, and the 9 Agda statements are closed by conversion |
| `embed.lp` | allMp_s, andElim_s, mt_s checked; exMono_s not checked; the file checks, so the proofs between the two logics hold |

Details:

- `goals_builtins.lp`, no proof: `P` has the type that Agda2Dedukti
  prints, `El _ (⇝ … D (λ _, ⋄ (prop …)))`. It is convertible with
  `El' D → Prop'` but not written so, and `P` is not read as a predicate:
  `P x` is sent as a constant `X`. The goal of allMp is
  `(forall x. X_2 -> X_3) -> (forall x. X_5) -> (forall x. X_7)`.
- `goals_map.lp`, holes: allMp_s 2 admitted steps, inst_s 1, exIntro_s 3,
  exMono_s 7; id_s and mp_s 1 bridge (`have: π ⊤ | need: π (a ⇒ a)`);
  andElim_s, orIntro_s and mt_s none.
- `embed.lp`, exMono_s: `Carcara: the translation cannot be checked:
  Unknown builtin "admit"`. It is the fourth why3 call of the file. The
  same formula as the only call of its file (`goals_map.lp` exMono_s) is
  checked. Not investigated.
- `stdlib_agda_coerce.lp` is not run by `run.sh`. It checks, with no
  critical pair. With it, eight statements were closed by
  `have h : π F {…}; refine h;` in a scratch file, with `h` proved by a
  postulated theorem of the Stdlib and not by why3. A wrong pairing and a
  wrong coercion rule were both refused.

The three approaches:

| | approach 1: builtins | approach 2: rules | approach 3: proofs |
|---|---|---|---|
| what relates the logics | the tactic reads the Agda connectives directly | `TYPE__And $A $B ↪ π (↑ A ∧ ↑ B)` and the like | `and_to`, `and_from` and the like, composed along the formula |
| what is assumed | nothing, but the replay is about the Stdlib and closes nothing | the rules on data types are assumptions | nothing |
| needs from the Agda file | | the `TYPE__*` symbols not `constant` | a function that eliminates each data type |
| closes the Agda goal | no | by conversion | by a term, built by the coercion rules |

A rule on a connective of the Stdlib must be avoided: a first version of
the map had a rule on `π (a ∨ b)`, and six of the nine translations of
Carcara stopped checking ("Missing subproofs").

## `tests/dk2agda`: the why3 test of dk2agda

The four files of `test_files/tests/OK/` of Deducteam/dk2agda (commit
149051c, 2020-07-31), ported to today's syntax. The header of each file
lists the changes. `why3.lp` has seven goals, in the logic of `logic.lp`
(`P`, `{|and|}`, …), which is not the one of the Stdlib.

    tests/dk2agda/run.sh     # 4 seconds

The seven translations are checked, with no admitted step. Each one needs
bridges, since the theorem is about the Stdlib: excluded_middle 1,
tautology, thm_and1, thm_and2, thm_or1 and thm_or2 2, thm_imp 3. Example,
thm_and1: `bridge premise a0: NEEDED | have: P ({|and|} a b) | need:
π (a ∧ b)`. The constants are reported as well (`bridge constant a_0: TYPE
| have: Prop | need: τ o`).

The rules of `mul` in `nat.lp`, kept as they were, give a warning for an
unjoinable critical pair.

## `tests/zf`: benchmark on lambdapi-zf

lambdapi-zf is Isabelle/ZF ported to lambdapi, in the logic of the Stdlib:
https://github.com/ciaran-matthew-dunne/lambdapi-zf, cloned in
`~/Workspace/lambdapi-zf` at 91e5260. It has 39 modules and 3,425
statements (`opaque symbol`, private or not), in 37 of the modules.

    tests/zf/run.sh                  # every module: 13 minutes with 16 jobs
    tests/zf/run.sh upair pair       # some modules
    TIMEOUT=10 JOBS=8 OUT=/some/dir tests/zf/run.sh

Each statement is tried alone: its file is what precedes it in its module,
with the original proofs, then the statement with `begin why3 end`. The
runner builds the object files of lambdapi-zf inside the clone first, and
runs no script of the clone. Results: `$OUT/results.tsv` (module, number,
name, line, seconds, outcome) and `$OUT/logs`; `$OUT` is removed at the
start of a run (default `$TMPDIR/lambdapi-zf`).

Outcomes with 5 s for CVC5:

| outcome | statements |
|---|---|
| checked, no hole | 4 |
| checked with holes | 29 |
| no proof | 3,390 |
| error | 2 |

- No hole: `ZF_Base.ballI`, `OrdQuant.oallI`, `OrdQuant.rallI`,
  `Inductive.refl_thin`.
- With holes: 20 have admitted steps (2 for 10 statements, 4 for 5, 5 for
  3, 11 and 13 for the two others), 9 have bridges only (1 to 3). The
  admitted steps that were traced to the Alethe proof are `reordering`,
  `bind`, and `assume` inside the anchor of a `bind`.
- The 33 are in OrdQuant (18), ZF_Base (8), Bin (3), Arith, Inductive, Int
  and Order (1 each): statements that are pure logic once a definition is
  unfolded, like the rules of the bounded quantifiers.
- No proof: 1,341 end in less than 2 s, 1,338 in 2 to 5 s, 711 use the 5 s.
- Errors: `pair.splitI` and `QPair.qsplitI`, an assertion of the tactic
  (see below).

Why so few are proved: the prover receives the statement and nothing else.
`empty ∈ Pow A` is sent with `∈`, `Pow` and `empty` as unknown symbols, and
none of the axioms of ZF. So this run measures the missing premises, not
the replay.

## What the why3 tactic does not do

Found by these tests, in `src/handle/why3_tactic.ml` as it is at eb194a0c.
None is fixed.

1. A definition that is unfolded leaves a β-redex, which is not reduced.
   `A ⊆ B` is `Ball A (λ x, x ∈ B)`: after unfolding, `(λ x, x ∈ B) x` is
   not read as `x ∈ B` and becomes a constant `X`. Seen on
   `upair.empty_in_Pow` with its two lemmas given as hypotheses (`have`):
   the lemma `Π A, π (empty ⊆ A)` is sent as
   `forall a. forall x. x ∈ empty -> X_11` (with `∈` for the name of the
   task), and CVC5 finds no proof. With the two lemmas written without
   `⊆`, it is sent as `forall a. forall x. x ∈ empty -> x ∈ a`, CVC5 proves
   the goal and the translation is checked (5 admitted steps).
2. Equality has no builtin: `x = y` is a constant `X`. 1,609 of the 3,425
   statements of lambdapi-zf have `=` or `≠`.
3. `∃ p` is read only when it is written `∃ x, p x`.
4. A predicate is read only when its type is written `τ _ → Prop` with the
   builtins, not when its type is only convertible with it (`P` of
   `logic.lp`, in `goals_builtins.lp`).
5. The goal must be written with the builtin `Prf`. The types that
   Agda2Dedukti prints, `El (prop …) A`, are refused (`goals.lp`), also
   when `Prf' A` unfolds to them.
6. `assert false` at line 375: a variable `R : τ ι → τ ι → Prop` that is
   applied and also passed as an argument (`π (R a b) → π (split R (Pair a
   b))`, `pair.splitI`).
7. A sort with arguments (`ι D`, `𝕃 a`) makes the tactic crash ("Type
   symbol … expects no arguments"; see AGENTS.md).

## Decided

For a logic that is not the one of the Stdlib, the logics are related by
proofs (approach 3), declared in a `.lp` file with commands that lambdapi
already has, and read by a minimal module on the side of the
reconstruction:

- `rule` on a function `read`: the formula of the Stdlib that a
  proposition is sent as. `read` stays stuck on an atom, where the tactic
  writes `↑`;
- `coerce_rule`: the proofs in both directions. The elaborator applies and
  composes them when a term of type `π F` is given where `El _ A` is
  expected;
- `builtin`: the names by which the tactic finds `read` and `↑`.

`tests/agda/stdlib_agda_coerce.lp` is that file for `logic.agda`.

Limits that are known:

- lambdapi refuses a builtin whose name is not registered in its code
  ("Bug: undeclared builtin"; `Builtin.register` in `src/core/builtin.ml`).
  The two `builtin` lines of the file are comments until the names
  `why3_read` and `why3_atom` are registered;
- a coercion fails on a term with unsolved holes ("KIND is not unifiable
  with TYPE" for a definition written with a λ without type). Inside a
  proof it works;
- the left-hand side of a coercion rule is written reduced
  (`TYPE__And $A $B`);
- coercion rules hold in every file that requires the file;
- `unif_rule` does not fit.

## Open

Nothing below has been asked for yet.

- Tactic: the seven points above. The first one comes before any
  benchmark with premises.
- Benchmark: give each statement of lambdapi-zf the lemmas that its
  original proof names, as hypotheses, so that the run measures the
  replay.
- Reconstruction: the module that reads `read` and `↑` and states the
  problem from an Agda goal (today `X_s` is written by hand in
  `goals_map.lp`); the registration of the two builtin names; the
  `Unknown builtin "admit"` of `embed.lp`.
- The goal is still admitted: the theorem of the translation is not
  applied to it, and the bridges are only reported.
- Termination of the rules of `stdlib_agda_map.lp` and
  `stdlib_agda_coerce.lp` was not studied. Lambdapi checks critical pairs
  only.

## Other libraries of Deducteam

The 69 repositories of https://github.com/Deducteam were looked at for
benchmark files. The ones with statements in today's syntax:

| repository | what it has |
|---|---|
| lambdapi-zf (not of Deducteam; in its opam repository) | chosen: the logic of the Stdlib, 3,425 statements |
| lambdapi-stdlib | tried before, see `tests/reconstruction/README.md` |
| Leo-III-lambdapi-lib | 7 files, 50 `opaque symbol` |
| lambdapi-zenon | 4 files of rules of Zenon: 51 `symbol` declarations, none of them `opaque` |
| dedukti_set_theory | 20 files, 82 `opaque symbol`, in its own logic |

A probe on rules of Zenon: the propositional ones are checked; the ones
with equality and the ones with `∃ p` are not proved (points 2 and 3).

## Working with these tests

- Nothing is installed: the runners pass `--map-dir` options. They go
  before the file, and none is given for a name that the `lambdapi.pkg` of
  the directory already maps.
- No script of a downloaded repository is run (`Makefile`, `check.py`):
  only `lambdapi check` on its files.
- `~/Workspace/carcara-lambdapi` has two fixes that are not committed and
  that the tests need.
- After a rebuild of lambdapi, run `tests/reconstruction/run.sh` first: it
  removes the object files that the new binary cannot load.
- Do not edit a runner, or a file it reads, while it runs.
