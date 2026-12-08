// Debug library (see ../README.md): shapes of problems and of proofs: long
// chains, wide formulas, many hypotheses, instantiations, witnesses,
// nested and alternating quantifiers.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;
// Propositional shapes.

opaque symbol chain8 (p1 p2 p3 p4 p5 p6 p7 p8 : Prop) :
  π (p1 ⇒ p2) → π (p2 ⇒ p3) → π (p3 ⇒ p4) → π (p4 ⇒ p5) → π (p5 ⇒ p6) →
  π (p6 ⇒ p7) → π (p7 ⇒ p8) → π p1 → π p8 ≔
begin why3 end;

opaque symbol chain_one_hyp (p1 p2 p3 p4 p5 : Prop) :
  π ((p1 ⇒ p2) ∧ (p2 ⇒ p3) ∧ (p3 ⇒ p4) ∧ (p4 ⇒ p5) ∧ p1) → π p5 ≔
begin why3 end;

opaque symbol chain_goal (p1 p2 p3 p4 : Prop) :
  π ((p1 ⇒ p2) ⇒ (p2 ⇒ p3) ⇒ (p3 ⇒ p4) ⇒ p1 ⇒ p4) ≔
begin why3 end;

opaque symbol conj8_elim (p1 p2 p3 p4 p5 p6 p7 p8 : Prop) :
  π (p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8) → π p5 ≔
begin why3 end;

opaque symbol conj6_intro (p1 p2 p3 p4 p5 p6 : Prop) :
  π p1 → π p2 → π p3 → π p4 → π p5 → π p6 →
  π (p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6) ≔
begin why3 end;

opaque symbol conj_perm (p1 p2 p3 p4 : Prop) :
  π (p1 ∧ p2 ∧ p3 ∧ p4) → π (p4 ∧ p3 ∧ p2 ∧ p1) ≔
begin why3 end;

opaque symbol disj_perm (p1 p2 p3 p4 : Prop) :
  π (p1 ∨ p2 ∨ p3 ∨ p4) → π (p4 ∨ p3 ∨ p2 ∨ p1) ≔
begin why3 end;

opaque symbol cases4 (p1 p2 p3 p4 q : Prop) :
  π (p1 ∨ p2 ∨ p3 ∨ p4) → π (p1 ⇒ q) → π (p2 ⇒ q) → π (p3 ⇒ q) →
  π (p4 ⇒ q) → π q ≔
begin why3 end;

opaque symbol pigeons (x11 x12 x21 x22 x31 x32 : Prop) :
  π (x11 ∨ x12) → π (x21 ∨ x22) → π (x31 ∨ x32) →
  π (¬ (x11 ∧ x21)) → π (¬ (x11 ∧ x31)) → π (¬ (x21 ∧ x31)) →
  π (¬ (x12 ∧ x22)) → π (¬ (x12 ∧ x32)) → π (¬ (x22 ∧ x32)) → π ⊥ ≔
begin why3 end;

opaque symbol iff_chain (p q r s : Prop) :
  π (p ⇔ q) → π (q ⇔ r) → π (r ⇔ s) → π (p ⇔ s) ≔
begin why3 end;

opaque symbol iff_nested (p q r : Prop) :
  π ((p ⇔ q) ⇔ r) → π p → π q → π r ≔
begin why3 end;

opaque symbol deep_imp (p q : Prop) :
  π ((((p ⇒ q) ⇒ q) ⇒ q) ⇒ (p ⇒ q)) ≔
begin why3 end;

opaque symbol mixed (p q r s : Prop) :
  π ((p ⇒ q) ∧ (r ⇒ s)) → π (p ∨ r) → π (¬ q) → π (s ∧ r) ≔
begin why3 end;

opaque symbol unused7 (p1 p2 p3 p4 p5 p6 p7 p8 q : Prop) :
  π p1 → π (p2 ∨ p3) → π (p4 ⇒ p5) → π (¬ p6) → π (p7 ⇔ p8) → π q →
  π ((p1 ∧ p2) ⇒ p3) → π q ≔
begin why3 end;

opaque symbol contra_hyps (p q : Prop) : π p → π (¬ p) → π q ≔
begin why3 end;

opaque symbol goal_top : π ⊤ ≔
begin why3 end;

opaque symbol goal_bot (p : Prop) : π (p ∧ ¬ p) → π ⊥ ≔
begin why3 end;

opaque symbol hyp_bot (p : Prop) : π ⊥ → π p ≔
begin why3 end;

// Instantiations.

opaque symbol inst3 : π (`∀ x, P x) → π (P a ∧ P b ∧ P (f a)) ≔
begin why3 end;

opaque symbol inst_iter :
  π (`∀ x, P x ⇒ P (f x)) → π (P a) → π (P (f (f (f (f a))))) ≔
begin why3 end;

opaque symbol inst_two_vars :
  π (`∀ x, `∀ y, E x y ⇒ E y x) → π (E a b) → π (E b a) ≔
begin why3 end;

opaque symbol inst_term :
  π (`∀ x, `∀ y, L x (g x y)) → π (L (f a) (g (f a) (g b c))) ≔
begin why3 end;

opaque symbol inst_four_vars :
  π (`∀ x, `∀ y, `∀ z, `∀ w, (E x y ∧ E z w) ⇒ E (g x z) (g y w)) →
  π (E a b) → π (E c d) → π (E (g a c) (g b d)) ≔
begin why3 end;

opaque symbol deep_term :
  π (`∀ x, P x ⇒ Q (g x x)) → π (P (g (g a b) (g b a))) →
  π (Q (g (g (g a b) (g b a)) (g (g a b) (g b a)))) ≔
begin why3 end;

// Witnesses.

opaque symbol witness : π (P (f a)) → π (`∃ x, P x) ≔
begin why3 end;

opaque symbol witness_and : π (P a) → π (Q a) → π (`∃ x, P x ∧ Q x) ≔
begin why3 end;

opaque symbol ex_elim :
  π (`∃ x, P x) → π (`∀ x, P x ⇒ Q x) → π (`∃ x, Q x) ≔
begin why3 end;

opaque symbol all_ex : π (`∀ x, P x) → π (`∃ x, P x) ≔
begin why3 end;

// Quantifiers and connectives.

opaque symbol ex_all : π (`∃ x, `∀ y, E x y) → π (`∀ y, `∃ x, E x y) ≔
begin why3 end;

opaque symbol all_swap : π (`∀ x, `∀ y, E x y) → π (`∀ y, `∀ x, E x y) ≔
begin why3 end;

opaque symbol ex_swap : π (`∃ x, `∃ y, E x y) → π (`∃ y, `∃ x, E x y) ≔
begin why3 end;

opaque symbol all_and :
  π ((`∀ x, P x ∧ Q x) ⇔ ((`∀ x, P x) ∧ (`∀ x, Q x))) ≔
begin why3 end;

opaque symbol ex_or :
  π ((`∃ x, P x ∨ Q x) ⇔ ((`∃ x, P x) ∨ (`∃ x, Q x))) ≔
begin why3 end;

opaque symbol not_all : π (¬ (`∀ x, P x) ⇔ (`∃ x, ¬ (P x))) ≔
begin why3 end;

opaque symbol not_ex : π (¬ (`∃ x, P x) ⇔ (`∀ x, ¬ (P x))) ≔
begin why3 end;

opaque symbol all_under_or (p : Prop) :
  π (p ∨ (`∀ x, P x)) → π (`∀ x, p ∨ P x) ≔
begin why3 end;

opaque symbol ex_under_and (p : Prop) :
  π (p ∧ (`∃ x, P x)) → π (`∃ x, p ∧ P x) ≔
begin why3 end;

opaque symbol all_under_imp (p : Prop) :
  π (p ⇒ (`∀ x, P x)) → π (`∀ x, p ⇒ P x) ≔
begin why3 end;

opaque symbol alternation :
  π (`∀ x, `∃ y, `∀ z, E x y ∧ (L y z ⇒ L z z)) → π (`∀ x, `∃ y, E x y) ≔
begin why3 end;

opaque symbol nested_ex :
  π (`∀ x, P x ⇒ (`∃ y, E x y ∧ P y)) → π (P a) →
  π (`∃ y, `∃ z, E a y ∧ E y z) ≔
begin why3 end;
