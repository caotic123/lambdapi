# Examples for the reconstruction pipeline

The pipeline, with `lambdapi check --experimental-smt-proofs`: the `why3`
tactic sends the goal to CVC5 and gets an Alethe proof;
`carcara translate lambdapi` turns it into a Lambdapi file; its lemmas are
lifted over the variables of the goal and checked in the current file
(`src/handle/reconstruction.ml`). The theorem is not applied to the goal
yet: the goal is admitted (`axiom _axN` warning). The examples record, for
every `why3` call, how far the pipeline gets.

## Setup

Checked on 2026-12-08. None of these needs to be installed: `run.sh` passes
`--map-dir` options.

| what | version | how |
|---|---|---|
| lambdapi | this branch, OCaml 4.14 | `eval $(opam env --switch=. --set-switch); dune build` |
| CVC5 | 1.4.2 | prover `CVC5` of `~/.why3.conf`: the static binary of the release, unpacked in `~/Workspace/cvc5-1.4.2` |
| Carcara | NotBad4U/carcara `lambdapi-refactor`, db66884a, with the two fixes of NotBad4U/carcara#1 | `git worktree add --detach ~/Workspace/carcara-lambdapi db66884a`, the two fixes, then `cargo build --release` there |
| Carcara's library | `alethe-lp/` of the same checkout | its lemma names must match the binary |
| Stdlib | Deducteam/lambdapi-stdlib d1d77a6 (2026-10-30) | `git clone` into `~/Workspace/lambdapi-stdlib` and `git checkout d1d77a6` |

CVC5 must have cvc5 #12617 (2026-04-20; releases 1.3.4 and later).
Before it, when enumeration instantiates a quantifier over a sort without
ground terms, CVC5 answers `unsat` and then prints `(error "Proof
unsupported by Alethe: contains Skolem (kind ground_term …")` instead of
a proof. The 1.3.4-dev build used until 2026-12-08 (380c9796) did so on
four problems of the debug library.

The Stdlib is pinned because 82df3c9 ("remove builtin "0" in Pos",
2026-11-03) needs a newer lambdapi than this branch: with it, `Pos.lp:790`
fails with "ℕ is not unifiable with ℙ".

`run.sh` finds the tools in the places above; set `LAMBDAPI`, `CARCARA_DIR`
(or `CARCARA` and `ALETHE`), `STDLIB` and `OUT` to use other ones (see
`run.sh --help`). Before running, it removes the `.lpo` files of the
libraries and of `tests/OK` that are older than the lambdapi binary (they
"are incompatible with current binary"), then compiles each module of
Carcara's library in its own process, as `alethe-lp/README.md` advises.

## Running

    tests/reconstruction/run.sh                          # every example
    tests/reconstruction/run.sh tests/reconstruction/prop.lp
    tests/reconstruction/run.sh --update                 # accept the outcomes
    tests/reconstruction/run.sh tests/reconstruction/debug/slow/*.lp

The first form skips `debug/slow`, whose sixteen checks take hours
together (see "Time"). The others take 7 minutes.

It prints one line per `why3` call (file, symbol, outcome), the totals,
what the theorems need to close their goals (see "What relates the theorem
to the goal"; not compared), and the Alethe rules of the translated proofs,
then compares the outcomes with `expected.txt`. It exits with 1 if they differ, and prints the diff. With
`--update` it writes them to `expected.txt` instead (only the lines of the
files that were run). The full logs (`--debug=h`, with each translation) are
in `$OUT/logs`, and each translation is in the `/tmp/lambdapi_carcara_*`
directory that the log names (`proof.alethe`, `problem.smt2`, `proof.lp`).

Outcomes:

| outcome | meaning |
|---|---|
| `checked` | translated, and the translation type-checks in the current file; the goal is still admitted |
| `… admit=RULE` | Carcara translated the proof only with `--admit-unsupported`: `RULE` has no translation |
| `not-checked: MSG` | the translation does not type-check; the goal is admitted |
| `no-translation: MSG` | Carcara failed in both modes; the goal is admitted |
| `error: MSG` | lambdapi stopped with an error at this call |
| `crash: MSG` | lambdapi stopped with an uncaught exception |
| `not-reached` | an earlier call of the file stopped lambdapi |

The outcomes are read from the output of the tactic with `--debug=h`:
`[carc] FILE:L:C translated (MODE) in DIR`, then `checked with sucess` or
`Carcara: the translation cannot be checked: MSG`. DIR keeps the SMT-LIB
problem, the Alethe proof and Carcara's translation.

## The examples

| file | what it exercises |
|---|---|
| `prop.lp` | 23 propositional problems, intuitionistic and classical; every constant is a variable of the goal |
| `fol.lp` | sorts, function and predicate symbols, `∀`/`∃` (`forall_inst`, `bind`, `sko_forall`, `qnt_join`) |
| `atoms.lp` | what the tactic does before CVC5: `simplify` of rules and definitions, opaque atoms, the simplification of `cvc5.drv` |
| `encoding.lp` | a goal in the encoding of `tests.OK` instead of the Stdlib |
| `schemas/*.lp` | one problem per way a goal can differ from the theorem of its translation (see "What relates the theorem to the goal"): each simplification rule of `cvc5.drv` in a hypothesis (`NAME_h`) and in the goal (`NAME_g`), the same under a connective (`nested.lp`), and what does not come from the driver (`misc.lp`) |
| `debug/*.lp` | the debug library: 143 calls about the symbols of another module (see "The debug library") |
| `fatal/*.lp` | one call each: invalid goal, and a crash of the why3 tactic, which stop lambdapi; `no_require.lp` has no `require` of Carcara's library, which the translation now requires itself, so it is checked |

## What relates the theorem to the goal

Carcara's theorem is the last symbol of its file. After the lifting, its
parameters are the constants of the problem, then one premise
`aN : π̇ (A ⸬ □)` per assumption of the proof, and its result is `π G'`,
where `A` and `G'` are the formulas that CVC5 received. With `--debug=h`,
once a translation is checked, the tactic compares each of them with the
goal (`bridges` in `reconstruction.ml`), and `run.sh` collects the lines in
`$OUT/bridges.txt` and prints the ones that are not `ok`.

| line | meaning |
|---|---|
| `constant X: ok` | the term of the goal that `X` stands for has the type of the parameter (`TYPE` if not) |
| `premise aN: ok` | `simp` gives a proof of `π A` from the hypothesis that `aN` stands for |
| `result: ok` | `simp` gives a proof of the goal from `π G'` |
| `…: NEEDED \| have: T \| need: U` | `simp` gives none: a term of type `T → U` is missing |
| `parameter X: no term of the goal` | the theorem has a parameter that the goal does not give |

`simp` tries the simplifications of the list `simps` in order (the log
line `simp NAME: T → U` tells which one applied), so `NEEDED` lists what
the list lacks. On 2026-12-07, over the 95 calls of `schemas/`, the 126
constants are all `ok`. With conversion alone, 60 premises and 50 results
are `ok`, 44 and 42 are `NEEDED`: the list below. With the rules of `∧` and
`¬ ¬ A ↦ A` as well, 70 and 56 are `ok`, 34 and 36 are `NEEDED`.

- Convertible as they are: every formula that the driver does not change,
  and `A ⇒ ⊥` for `¬ A` (the definition of `¬` in the Stdlib).
- Every other rule of the driver needs a proof, in one direction for a
  hypothesis (`π H → π simp(H)`) and in the other for the goal
  (`π simp(G) → π G`). They are intuitionistic, except:
  - `¬ ¬ A` to `A` needs `¬¬ₑ`. It is asked for a hypothesis (not_not_h),
    and for the goal when `¬ ¬ A` is on the left of `⇒` (in_imp_l_g). The
    converse, `A` to `¬ ¬ A`, is intuitionistic;
  - an unused variable needs an element of its type: `(∀ x, A)` to `A` for
    a hypothesis (all_unused_h, all_drop_h), `A` to `(∃ x, A)` for the goal
    (ex_unused_g, ex_drop_g).
- A rule applied under a connective (`nested.lp`) needs the proof of the
  rule to be carried through the connective. The direction is reversed on
  the left of `⇒` and under `¬`, and `⇔` needs both.
- `⇔` is not a rule of the driver: Why3 prints it as `=`, and Carcara
  reads `=` as the equality of `o`. A hypothesis needs
  `π (A ⇔ B) → π (A = B)` (`prop_ext`, an axiom of `alethe.core`) and the
  goal needs the converse.
- CVC5 prints one `assume` for assertions that are the same formula
  (`misc.lp` hyp_twice, hyp_twice_simp, hyp_not_goal), so `aN` is not the
  N-th hypothesis. Carcara names its theorem after the last `assume`, the
  negation of the goal: here `a1`, which the tactic takes for the second
  hypothesis. The lifting drops the theorem and makes it a parameter of
  the other lemmas. The outcome is still `checked`; the lines
  `parameter hGoal: no term of the goal` show it.
- `encoding.lp`: `Prop`, `π` and `⇒` of `tests.OK` are not the symbols of
  the Stdlib, so no constant, premise or result is related, although the
  translation is checked.

## The debug library

`debug/` is a larger set of problems that CVC5 can prove from the goal
alone, to see where the pipeline stops. Its problems are about the symbols
of `debug/sig.lp` (two sorts, constants, functions, predicates), which is
another module, as in a development that uses a library.

| file | calls | what it has | checked |
|---|---|---|---|
| `pelletier_prop.lp` | 17 | Pelletier's problems 1 to 17 | 17 |
| `pelletier_mono.lp` | 12 | Pelletier's problems 18 to 33, monadic | 12 |
| `pelletier_full.lp` | 6 | Pelletier's problems 35 to 59, with relations and functions | 6 |
| `theory.lp` | 19 | statements of a library, whose axioms are premises: orders, equivalences, functions, sets, two sorts | 19 |
| `shapes.lp` | 40 | long chains, wide formulas, many hypotheses, instantiations, witnesses, nested quantifiers | 40 |
| `usage.lp` | 23 | the ways the tactic is called: named hypotheses, local variables, several calls in a proof, `have`, `set`, `simplify`, function variables, hypotheses whose type is a product | 23 |
| `names.lp` | 23 | names that SMT-LIB cannot write, and names of SMT-LIB, of Alethe and of Carcara's translation | 23 |
| `fatal/*.lp` | 3 | one call each: the problems of the families that stop lambdapi | |
| `slow/*.lp` | 16 | one call each: the tactic takes more than a minute; not run by default | |

What the first runs of the library found, and is fixed (2026-12-08):

- Names. Why3's printer renames what SMT-LIB cannot write (`ev'` was
  `evqt`, `Ψ` was `zzzz`), the names of SMT-LIB and of provers (`not`,
  `true`, `map`, `member`) and the names used twice, so the translation
  had names that the goal does not have ("Unknown symbol", 9 calls). A
  variable of the goal named `t2` or `hGoal`, or a bound variable named
  `a0`, clashed with a name of Carcara's translation, and Carcara does not
  parse a proof with a symbol named `cl`. The why3 tactic now gives each
  symbol and each bound variable a name that the printer keeps: its
  letters and digits, `_`, and a number (`ev_3`;
  `Why3_tactic.fresh_id`). The translation refers to a symbol of the goal
  by this name, which `keep_goal_symbols` puts in scope. A symbol of the
  goal can then have the name of a symbol of the libraries that the
  translation opens (`nat`, `even`).
- Instantiation. Without `--enum-inst`, CVC5 answers `unknown` when no
  ground term triggers E-matching (17 problems of the library). The
  option is now one of `cvc5_proof_options`.
- Proofs that CVC5 did not print (pel22, pel37, pel59, all_ex): see
  "Setup". With CVC5 1.4.2 the Skolem is printed as `(choice ((x T))
  true)`, and the four translations are checked.
- Carcara: the substitution of an anchor under a quantifier that binds
  several variables (NotBad4U/carcara#1). The conclusion of a `sko_forall` step over
  `∀ x y` was restated with the Skolem terms under the binders, and the
  `rewrite` of its script found no subterm ("No subterm of … matches",
  7 calls whose goal is `∀ x, ∀ y, …`; "Missing subproofs" for
  euclid_trans).
- Carcara: a panic on a `bind` subproof that closes on the subproof of an
  inner binder (pel42; same PR).
- Function variables. A variable `u : τ ind → τ ind` was not declared in
  the Why3 task, and a term `u x` then hit `assert false` in
  `translate_term` (`fun_var` of `fol.lp`, `unused_ho_hyp`). It is now a
  function symbol of the task, and a variable that the task does not have
  makes its atom opaque instead of crashing.
- Hypotheses whose type is a product. `π p → π q` and `Π x, π (P x)` are
  the normal forms of `π (p ⇒ q)` and `π (∀ x, P x)` with the rules of
  the Stdlib, e.g. after `simplify`, and were not sent. They are now
  translated as `⇒` and `∀` (`Why3_tactic.translate_hyp`; `hyp_arrow`,
  `hyp_prod`, `hyp_mixed`, `hyp_simplified`).

What the library shows now:

- Every proof that CVC5 finds is translated, and every translation that
  is run is checked (140 calls).
- Rules without a translation. 53 of the 140 translations need
  `--admit-unsupported`: `qnt_join` 21, `aci_simp` 15, `not_equiv1` 8,
  `miniscope_split` 5, `miniscope_distribute` 4. Their steps are admitted
  in the translation: these rules are accepted as axioms for now.
- Time. The translation itself is checked fast: the one of pel42 (143
  lemmas, 1681 lines) takes 1.5 s as a file of its own, and more than
  150 s through the tactic. `Lift` renames a lemma as soon as a symbol
  with the same root exists (`Name.get_safe_prefix` gives `t1_t2` for
  `t1_t1` after `t1_t0`, `t2` for `t1` after `t0`), which is almost
  always, and starts the proof of each lemma with one `set old ≔ new`
  per renamed lemma before it: 9122 `set` for pel42, each of which binds
  the context again (`Env.to_prod`). The same happens with one
  `set t ≔ t x₁ … xₖ` per previous lemma when the goal has variables or
  hypotheses. Only pel42 was measured this way. The 16 problems of `slow/`
  are the ones where the tactic takes more than a minute; each file has
  its times.
- What the why3 tactic does not send (`debug/fatal`): the definition of a
  symbol (`definition.lp`) and its rewriting rule (`rewriting.lp`). The
  goal is translated as it is written, so the symbol is an uninterpreted
  predicate. With `simplify; why3` both are checked; `simplify` does not
  reach a hypothesis that is already in the context.
- CVC5 does not prove `surj_comp.lp`: its first hypothesis,
  `∀ y, ∃ x, E (f x) y`, has no trigger for E-matching, and `--enum-inst`
  enumerates terms without end (no answer after 120 s). With
  `--finite-model-find` CVC5 answers at once, and the translation of that
  proof is checked.
- What the theorem needs to close the goal, for the 140 checked calls: the
  173 constants are the ones of the goal, 8 of 232 premises and 22 of 140
  results need a proof. 27 of these 30 are `⇔` in the goal for `=` in the
  theorem, 2 are `⊤` for `X ⇔ X` (pel2, pel11), and 1 is `p ∨ ¬ p` for
  `p ∨ ¬ ¬ ¬ p` (pel7).

The Stdlib was tried instead of this library, and is not used. Each of its
605 theorems (d1d77a6) was stated again with the proof `why3`, one file
each: 8 are translated and checked, CVC5 does not prove 498, the why3
tactic crashes on 92, and 7 were not stated properly by the extraction.
The tactic sends the goal and its hypotheses, not the lemmas and the
rewriting rules of the library, and `=` is not one of its builtins, so
most statements are not valid for CVC5. The crashes are in the
translation to Why3: "predicate (=) 'a 'a" for 60 (a variable `a : Set`,
as in `fatal/poly.lp`), "Type symbol list expects no arguments" (also
`sum`, `×`) for 29, and an assertion of `translate_prop` for 3. So the
Stdlib tests the why3 tactic and not the reconstruction. This was measured
before the fixes above.

## Outcomes on 2026-12-08

283 calls: 278 checked, 4 errors and 1 crash. No translation fails to
check, and CVC5 gives no proof that Carcara does not translate.
`expected.txt` has the details.

- Outside `debug/` (140 calls: 138 checked, 1 error and 1 crash, both in
  `fatal/`), four translations need `--admit-unsupported`: Carcara's
  Lambdapi backend has no `not_equiv1` (`prop.lp` distrib, de_morgan), no
  `qnt_join` (`fol.lp` all_swap) and no `aci_simp` (`schemas/misc.lp`
  ex_hyp).
- `debug/` (143 calls): 140 checked and 3 errors, in `debug/fatal` (see
  "The debug library").
- The goal is admitted in every case: the theorem of the translation is not
  applied to the goal yet.
- The sort and the predicate of `fol.lp` and `atoms.lp` are named `num` and
  `ev`, not `nat` and `even`, which are symbols of `Stdlib.Nat`, which the
  translation opens. This is no longer needed: the translation has the
  names of the problem (`nat_0`, `even_2`), not the ones of the goal.
- `fatal/poly.lp`: a variable `a : Set` makes Why3's printer fail
  ("polymorphism must be encoded"). The problem of the former
  `fatal/fun_var.lp` is now `fol.lp` fun_var.
- The problem of the former `fatal/ex_all.lp`, which CVC5 proves only with
  `--enum-inst`, is now `fol.lp` ex_all.
