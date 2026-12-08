// Fatal: valid, but CVC5 gives no answer in 10 s, nor in 120 s (2026-12-08,
// CVC5 1.3.4-dev). The first hypothesis has no trigger for E-matching (its
// atom has the variable of the inner quantifier), and --enum-inst
// enumerates terms without end. With --finite-model-find CVC5 answers at
// once, and the translation of its proof is checked (qnt_join admitted).
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

opaque symbol surj_comp :
  π (`∀ y, `∃ x, E (f x) y) → π (`∀ x, `∀ y, E x y ⇒ E (f x) (f y)) →
  π (`∀ x, `∀ y, `∀ z, (E x y ∧ E y z) ⇒ E x z) →
  π (`∀ y, `∃ x, E (f (f x)) y) ≔
begin why3 end;
