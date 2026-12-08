// Slow: CVC5 proves it and Carcara translates its proof, but the tactic
// takes more than a minute to check the translation (2026-12-08):
// not over after 150 s with CVC5 1.4.2, checked in 401 s with
// CVC5 1.3.4-dev.
// Not run by default: see "Time" in ../../README.md.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

opaque symbol euclid_trans :
  π (`∀ x, E x x) → π (`∀ x, `∀ y, `∀ z, (E x y ∧ E x z) ⇒ E y z) →
  π (`∀ x, `∀ y, `∀ z, (E x y ∧ E y z) ⇒ E x z) ≔
begin why3 end;
