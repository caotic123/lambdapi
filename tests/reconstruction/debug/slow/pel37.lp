// Slow: CVC5 proves it and Carcara translates its proof, but the tactic
// takes more than a minute to check the translation (2026-12-08):
// not over after 150 s with CVC5 1.4.2.
// Not run by default: see "Time" in ../../README.md.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

opaque symbol pel37 :
  π (`∀ z, `∃ w, `∀ x, `∃ y,
       (P2 x z ⇒ P2 y w) ∧ P2 y z ∧ (P2 y w ⇒ (`∃ u, Q2 u w))) →
  π (`∀ x, `∀ z, ¬ (P2 x z) ⇒ (`∃ y, Q2 y z)) →
  π ((`∃ x, `∃ y, Q2 x y) ⇒ (`∀ x, R2 x x)) →
  π (`∀ x, `∃ y, R2 x y) ≔
begin why3 end;
