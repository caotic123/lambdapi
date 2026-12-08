// Debug library (see ../README.md): the problems of monadic predicate
// logic of F. J. Pelletier, "Seventy-five problems for testing automatic
// theorem provers", J. Automated Reasoning 2, 1986, with their numbers.
// The predicate R of the paper is U here. The checks of 21, 26, 28, 29 and
// 34 take more than a minute (slow/).
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

opaque symbol pel18 : π (`∃ y, `∀ x, F y ⇒ F x) ≔
begin why3 end;

opaque symbol pel19 : π (`∃ x, `∀ y, `∀ z, (P y ⇒ Q z) ⇒ (P x ⇒ Q x)) ≔
begin why3 end;

opaque symbol pel20 :
  π ((`∀ x, `∀ y, `∃ z, `∀ w, (P x ∧ Q y) ⇒ (U z ∧ S w))
     ⇒ ((`∃ x, `∃ y, P x ∧ Q y) ⇒ (`∃ z, U z))) ≔
begin why3 end;

opaque symbol pel22 (p : Prop) :
  π ((`∀ x, p ⇔ F x) ⇒ (p ⇔ (`∀ x, F x))) ≔
begin why3 end;

opaque symbol pel23 (p : Prop) :
  π ((`∀ x, p ∨ F x) ⇔ (p ∨ (`∀ x, F x))) ≔
begin why3 end;

opaque symbol pel24 :
  π (¬ (`∃ x, S x ∧ Q x)) → π (`∀ x, P x ⇒ (Q x ∨ U x)) →
  π (¬ (`∃ x, P x) ⇒ (`∃ x, Q x)) → π (`∀ x, (Q x ∨ U x) ⇒ S x) →
  π (`∃ x, P x ∧ U x) ≔
begin why3 end;

opaque symbol pel25 :
  π (`∃ x, P x) → π (`∀ x, F x ⇒ (¬ (G x) ∧ U x)) →
  π (`∀ x, P x ⇒ (G x ∧ F x)) →
  π ((`∀ x, P x ⇒ Q x) ∨ (`∃ x, P x ∧ U x)) →
  π (`∃ x, Q x ∧ P x) ≔
begin why3 end;

opaque symbol pel27 :
  π (`∃ x, F x ∧ ¬ (G x)) → π (`∀ x, F x ⇒ H x) →
  π (`∀ x, (J x ∧ I x) ⇒ F x) →
  π ((`∃ x, H x ∧ ¬ (G x)) ⇒ (`∀ x, I x ⇒ ¬ (H x))) →
  π (`∀ x, J x ⇒ ¬ (I x)) ≔
begin why3 end;

opaque symbol pel30 :
  π (`∀ x, (F x ∨ G x) ⇒ ¬ (H x)) →
  π (`∀ x, (G x ⇒ ¬ (I x)) ⇒ (F x ∧ H x)) →
  π (`∀ x, I x) ≔
begin why3 end;

opaque symbol pel31 :
  π (¬ (`∃ x, F x ∧ (G x ∨ H x))) → π (`∃ x, I x ∧ F x) →
  π (`∀ x, ¬ (H x) ⇒ J x) →
  π (`∃ x, I x ∧ J x) ≔
begin why3 end;

opaque symbol pel32 :
  π (`∀ x, (F x ∧ (G x ∨ H x)) ⇒ I x) → π (`∀ x, (I x ∧ H x) ⇒ J x) →
  π (`∀ x, K x ⇒ H x) →
  π (`∀ x, (F x ∧ K x) ⇒ J x) ≔
begin why3 end;

opaque symbol pel33 :
  π ((`∀ x, (P a ∧ (P x ⇒ P b)) ⇒ P c)
     ⇔ (`∀ x, (¬ (P a) ∨ (P x ∨ P c)) ∧ (¬ (P a) ∨ (¬ (P b) ∨ P c)))) ≔
begin why3 end;
