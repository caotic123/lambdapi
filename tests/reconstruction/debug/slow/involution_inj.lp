// Slow: CVC5 proves it and Carcara translates its proof, but the tactic
// takes more than a minute to check the translation (2026-12-08):
// checked in 84 s with CVC5 1.4.2.
// Not run by default: see "Time" in ../../README.md.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

opaque symbol involution_inj :
  π (`∀ x, E (f (f x)) x) → π (`∀ x, `∀ y, E x y ⇒ E (f x) (f y)) →
  π (`∀ x, `∀ y, E x y ⇒ E y x) →
  π (`∀ x, `∀ y, `∀ z, (E x y ∧ E y z) ⇒ E x z) →
  π (`∀ x, `∀ y, E (f x) (f y) ⇒ E x y) ≔
begin why3 end;
