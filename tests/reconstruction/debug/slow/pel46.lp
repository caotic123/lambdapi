// Slow: CVC5 proves it and Carcara translates its proof, but the tactic
// takes more than a minute to check the translation (2026-12-08):
// not over after 150 s with CVC5 1.4.2, checked in 143 s with
// CVC5 1.3.4-dev.
// Not run by default: see "Time" in ../../README.md.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

opaque symbol pel46 :
  π (`∀ x, (F x ∧ (`∀ y, (F y ∧ H2 y x) ⇒ G y)) ⇒ G x) →
  π ((`∃ x, F x ∧ ¬ (G x))
     ⇒ (`∃ x, F x ∧ ¬ (G x) ∧ (`∀ y, (F y ∧ ¬ (G y)) ⇒ J2 x y))) →
  π (`∀ x, `∀ y, (F x ∧ F y ∧ H2 x y) ⇒ ¬ (J2 y x)) →
  π (`∀ x, F x ⇒ G x) ≔
begin why3 end;
