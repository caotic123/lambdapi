// Fatal: valid, but the why3 tactic translates the goal as it is written:
// both is sent as a predicate without its definition, so CVC5 answers
// unknown. With "simplify; why3" the goal is unfolded first and the
// translation is checked; simplify does not reach a hypothesis that is
// already in the context (2026-12-08).
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

// A predicate with a definition, and one with a rewriting rule.
symbol both x ≔ P x ∧ Q x;
symbol twice : τ ind → Prop;
rule twice $x ↪ P $x ∧ P (f $x);

// A predicate with a definition: the problem needs its unfolding.
opaque symbol definition : π (both a) → π (P a) ≔
begin why3 end;
