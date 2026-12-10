// Port to today's syntax of test_files/tests/OK/why3.lp of
// https://github.com/Deducteam/dk2agda (commit 149051c, 2020-07-31), itself
// a copy of a test of lambdapi. Changes:
// - ";" after each command and tactic, "set prover" written "prover",
//   "theorem ... proof ... qed" written "opaque symbol ... ≔ begin ... end";
// - the prover is CVC5 and not Alt-Ergo: the replay of the proof needs it;
// - the builtins "all", "ex" and "eqv", which today's why3 tactic asks for
//   and logic.lp does not declare. logic.lp has no existential quantifier
//   and no equivalence: they are declared here, without any rule.
require open tests.dk2agda.logic;
require open tests.dk2agda.nat;

builtin "all" ≔ all;
constant symbol ex : Π (a : U), (T a → Prop) → Prop;
builtin "ex" ≔ ex;
constant symbol eqv : Prop → Prop → Prop;
builtin "eqv" ≔ eqv;

prover "CVC5";
prover_timeout 2;


opaque symbol tautology : Π (a : Prop), P a → P a ≔
begin
    assume a pa;
    why3
end;

opaque symbol thm_and1 : Π (a b : Prop), P ({|and|} a b) → P a ≔
begin
    assume a b pab;
    why3
end;


opaque symbol thm_and2 : Π (a b : Prop), P ({|and|} a b) → P b ≔
begin
    assume a b pab;
    why3
end;

opaque symbol excluded_middle : Π (a : Prop), P (or a (not a)) ≔
begin
    assume a;
    why3
end;

opaque symbol thm_or1 : Π (a b : Prop), P a → P (or a b) ≔
begin
    assume a b pa;
    why3
end;

opaque symbol thm_or2 : Π (a b : Prop), P b → P (or a b) ≔
begin
    assume a b pb;
    why3
end;

opaque symbol thm_imp : Π (a b : Prop), P (imp a b) → P a → P b ≔
begin
    assume a b pab pa;
    why3
end;
