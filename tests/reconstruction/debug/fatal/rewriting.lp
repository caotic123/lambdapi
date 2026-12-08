// Fatal: valid, but the why3 tactic translates the goal as it is written:
// twice is sent as a predicate without its rewriting rule, so CVC5 answers
// unknown. With "simplify; why3" the goal is rewritten first and the
// translation is checked (2026-12-08).
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

// A predicate with a definition, and one with a rewriting rule.
symbol both x ≔ P x ∧ Q x;
symbol twice : τ ind → Prop;
rule twice $x ↪ P $x ∧ P (f $x);

// A predicate with a rewriting rule.
opaque symbol rewriting : π (twice a) → π (P (f a)) ≔
begin why3 end;
