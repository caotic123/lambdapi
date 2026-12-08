// Debug library (see ../README.md): statements in the style of a library,
// whose axioms are premises. E stands for an equality, L for an order.
// The statement that stops lambdapi is in fatal/, and the ones whose check
// takes more than a minute in slow/.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;
// Orders.

opaque symbol le_chain :
  π (`∀ x, `∀ y, `∀ z, (L x y ∧ L y z) ⇒ L x z) →
  π (L a b) → π (L b c) → π (L c d) → π (L a d) ≔
begin why3 end;

opaque symbol lt_asym :
  π (`∀ x, ¬ (L x x)) → π (`∀ x, `∀ y, `∀ z, (L x y ∧ L y z) ⇒ L x z) →
  π (`∀ x, `∀ y, L x y ⇒ ¬ (L y x)) ≔
begin why3 end;

opaque symbol total_refl : π (`∀ x, `∀ y, L x y ∨ L y x) → π (`∀ x, L x x) ≔
begin why3 end;

opaque symbol least_unique :
  π (`∀ x, L a x) → π (`∀ x, L b x) →
  π (`∀ x, `∀ y, (L x y ∧ L y x) ⇒ E x y) → π (E a b) ≔
begin why3 end;

opaque symbol upper_bound :
  π (`∀ x, `∀ y, L x (g x y)) → π (`∀ x, `∀ y, L y (g x y)) →
  π (`∀ x, `∀ y, `∀ z, (L x y ∧ L y z) ⇒ L x z) →
  π (`∀ x, `∀ y, `∀ z, L x (g (g x y) z)) ≔
begin why3 end;

opaque symbol monotone :
  π (`∀ x, `∀ y, L x y ⇒ L (f x) (f y)) → π (L a b) →
  π (L (f (f (f a))) (f (f (f b)))) ≔
begin why3 end;

// Equivalences.

opaque symbol serial_refl :
  π (`∀ x, `∀ y, E x y ⇒ E y x) →
  π (`∀ x, `∀ y, `∀ z, (E x y ∧ E y z) ⇒ E x z) →
  π (`∀ x, `∃ y, E x y) → π (`∀ x, E x x) ≔
begin why3 end;

opaque symbol euclid_sym :
  π (`∀ x, E x x) → π (`∀ x, `∀ y, `∀ z, (E x y ∧ E x z) ⇒ E y z) →
  π (`∀ x, `∀ y, E x y ⇒ E y x) ≔
begin why3 end;

// Functions.

opaque symbol congruence :
  π (`∀ x, `∀ y, E x y ⇒ E (f x) (f y)) → π (E a b) →
  π (E (f (f a)) (f (f b))) ≔
begin why3 end;

opaque symbol inj_comp :
  π (`∀ x, `∀ y, E (f x) (f y) ⇒ E x y) →
  π (`∀ x, `∀ y, E (f (f x)) (f (f y)) ⇒ E x y) ≔
begin why3 end;

opaque symbol image :
  π (`∀ x, P x ⇒ Q (f x)) → π (`∀ x, Q x ⇒ S (f x)) → π (P a) →
  π (S (f (f a))) ≔
begin why3 end;

// Sets, as predicates.

opaque symbol subset_trans :
  π (`∀ x, P x ⇒ Q x) → π (`∀ x, Q x ⇒ S x) → π (`∀ x, P x ⇒ S x) ≔
begin why3 end;

opaque symbol disjoint_subset :
  π (`∀ x, ¬ (P x ∧ Q x)) → π (`∀ x, S x ⇒ P x) →
  π (`∀ x, ¬ (S x ∧ Q x)) ≔
begin why3 end;

opaque symbol inter_union :
  π (`∀ x, U x ⇔ (P x ∧ (Q x ∨ S x))) →
  π (`∀ x, U x ⇔ ((P x ∧ Q x) ∨ (P x ∧ S x))) ≔
begin why3 end;

opaque symbol nonempty_subset :
  π (`∃ x, P x) → π (`∀ x, P x ⇒ Q x) → π (¬ (`∀ x, ¬ (Q x))) ≔
begin why3 end;

opaque symbol drinker : π (`∃ x, P x ⇒ (`∀ y, P y)) ≔
begin why3 end;

// Two sorts.

opaque symbol map_pred : π (`∀ x, P x ⇒ T (h x)) → π (P a) → π (T (h a)) ≔
begin why3 end;

opaque symbol map_all : π (`∀ y, T y) → π (`∀ x, T (h x)) ≔
begin why3 end;

opaque symbol map_ex : π (`∃ x, T (h x)) → π (`∃ y, T y) ≔
begin why3 end;
