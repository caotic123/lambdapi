// Slow: CVC5 proves it and Carcara translates its proof, but the tactic
// takes more than a minute to check the translation (2026-12-08):
// checked in 140 s with CVC5 1.4.2, checked in 116 s with
// CVC5 1.3.4-dev.
// Not run by default: see "Time" in ../../README.md.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

opaque symbol pel28 :
  π (`∀ x, P x ⇒ (`∀ x, Q x)) →
  π ((`∀ x, Q x ∨ U x) ⇒ (`∃ x, Q x ∧ S x)) →
  π ((`∃ x, S x) ⇒ (`∀ x, F x ⇒ G x)) →
  π (`∀ x, (P x ∧ F x) ⇒ G x) ≔
begin why3 end;
