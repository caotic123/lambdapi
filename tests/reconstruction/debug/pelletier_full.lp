// Debug library (see ../README.md): the problems of full predicate logic
// without identity of F. J. Pelletier, "Seventy-five problems for testing
// automatic theorem provers", J. Automated Reasoning 2, 1986, with their
// numbers. A relation X of the paper is X2 here. The checks of 36, 37, 40,
// 41, 42, 45, 46 and 60 take more than a minute (slow/). Problems 38 and 47
// are left out.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

opaque symbol pel35 : π (`∃ x, `∃ y, P2 x y ⇒ (`∀ x, `∀ y, P2 x y)) ≔
begin why3 end;

opaque symbol pel39 : π (¬ (`∃ x, `∀ y, F2 y x ⇔ ¬ (F2 y y))) ≔
begin why3 end;

opaque symbol pel43 :
  π (`∀ x, `∀ y, Q2 x y ⇔ (`∀ z, F2 z x ⇔ F2 z y)) →
  π (`∀ x, `∀ y, Q2 x y ⇔ Q2 y x) ≔
begin why3 end;

opaque symbol pel44 :
  π (`∀ x, F x ⇒ ((`∃ y, G y ∧ H2 x y) ∧ (`∃ y, G y ∧ ¬ (H2 x y)))) →
  π (`∃ x, J x ∧ (`∀ y, G y ⇒ H2 x y)) →
  π (`∃ x, J x ∧ ¬ (F x)) ≔
begin why3 end;

// With functions.

opaque symbol pel57 :
  π (F2 (g a b) (g b c)) → π (F2 (g b c) (g a c)) →
  π (`∀ x, `∀ y, `∀ z, (F2 x y ∧ F2 y z) ⇒ F2 x z) →
  π (F2 (g a b) (g a c)) ≔
begin why3 end;

opaque symbol pel59 :
  π (`∀ x, F x ⇔ ¬ (F (f x))) → π (`∃ x, F x ∧ ¬ (F (f x))) ≔
begin why3 end;
