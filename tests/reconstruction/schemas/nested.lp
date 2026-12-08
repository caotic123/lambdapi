// Schemas for what relates a goal to the theorem of its translation (see
// README.md): a simplification inside a formula. The rule is that of the
// subformula; the bridge has to go through the connective around it.
//
// A problem NAME_h has a hypothesis that Why3's driver simplifies, and
// NAME_g a goal that it simplifies: the comment gives the rule.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

constant symbol num : Set;
symbol ev : τ num → Prop;

// (¬ ¬ q) ∧ p  becomes  q ∧ p
opaque symbol in_and_l_h (p q : Prop) : π ((¬ ¬ q) ∧ p) → π (q ∧ p) ≔
begin why3 end;

opaque symbol in_and_l_g (p q : Prop) : π (q ∧ p) → π ((¬ ¬ q) ∧ p) ≔
begin why3 end;

// p ∧ ¬ ¬ q  becomes  p ∧ q
opaque symbol in_and_r_h (p q : Prop) : π (p ∧ ¬ ¬ q) → π (p ∧ q) ≔
begin why3 end;

opaque symbol in_and_r_g (p q : Prop) : π (p ∧ q) → π (p ∧ ¬ ¬ q) ≔
begin why3 end;

// (¬ ¬ q) ∨ p  becomes  q ∨ p
opaque symbol in_or_l_h (p q : Prop) : π ((¬ ¬ q) ∨ p) → π (q ∨ p) ≔
begin why3 end;

opaque symbol in_or_l_g (p q : Prop) : π (q ∨ p) → π ((¬ ¬ q) ∨ p) ≔
begin why3 end;

// p ∨ ¬ ¬ q  becomes  p ∨ q
opaque symbol in_or_r_h (p q : Prop) : π (p ∨ ¬ ¬ q) → π (p ∨ q) ≔
begin why3 end;

opaque symbol in_or_r_g (p q : Prop) : π (p ∨ q) → π (p ∨ ¬ ¬ q) ≔
begin why3 end;

// (¬ ¬ q) ⇒ p  becomes  q ⇒ p
opaque symbol in_imp_l_h (p q : Prop) : π ((¬ ¬ q) ⇒ p) → π (q ⇒ p) ≔
begin why3 end;

opaque symbol in_imp_l_g (p q : Prop) : π (q ⇒ p) → π ((¬ ¬ q) ⇒ p) ≔
begin why3 end;

// p ⇒ ¬ ¬ q  becomes  p ⇒ q
opaque symbol in_imp_r_h (p q : Prop) : π (p ⇒ ¬ ¬ q) → π (p ⇒ q) ≔
begin why3 end;

opaque symbol in_imp_r_g (p q : Prop) : π (p ⇒ q) → π (p ⇒ ¬ ¬ q) ≔
begin why3 end;

// ¬ (q ∧ ⊤)  becomes  ¬ q
opaque symbol in_not_h (p q : Prop) : π (¬ (q ∧ ⊤)) → π (¬ q) ≔
begin why3 end;

opaque symbol in_not_g (p q : Prop) : π (¬ q) → π (¬ (q ∧ ⊤)) ≔
begin why3 end;

// (¬ ¬ q) ⇔ p  becomes  q ⇔ p
opaque symbol in_iff_h (p q : Prop) : π ((¬ ¬ q) ⇔ p) → π (q ⇔ p) ≔
begin why3 end;

opaque symbol in_iff_g (p q : Prop) : π (q ⇔ p) → π ((¬ ¬ q) ⇔ p) ≔
begin why3 end;

// `∀ x, ¬ ¬ ev x  becomes  `∀ x, ev x
opaque symbol in_all_h (p q : Prop) : π (`∀ x, ¬ ¬ ev x) → π (`∀ x, ev x) ≔
begin why3 end;

opaque symbol in_all_g (p q : Prop) : π (`∀ x, ev x) → π (`∀ x, ¬ ¬ ev x) ≔
begin why3 end;

// `∃ x, ¬ ¬ ev x  becomes  `∃ x, ev x
opaque symbol in_ex_h (p q : Prop) : π (`∃ x, ¬ ¬ ev x) → π (`∃ x, ev x) ≔
begin why3 end;

opaque symbol in_ex_g (p q : Prop) : π (`∃ x, ev x) → π (`∃ x, ¬ ¬ ev x) ≔
begin why3 end;

// q ∧ (p ⇒ ⊤)  becomes  q
opaque symbol in_and_imp_top_h (p q : Prop) : π (q ∧ (p ⇒ ⊤)) → π (q) ≔
begin why3 end;

opaque symbol in_and_imp_top_g (p q : Prop) : π (q) → π (q ∧ (p ⇒ ⊤)) ≔
begin why3 end;

// q ∧ (p ⇒ p)  becomes  q
opaque symbol in_and_imp_same_h (p q : Prop) : π (q ∧ (p ⇒ p)) → π (q) ≔
begin why3 end;

opaque symbol in_and_imp_same_g (p q : Prop) : π (q) → π (q ∧ (p ⇒ p)) ≔
begin why3 end;

// q ∧ (⊤ ⇒ p)  becomes  q ∧ p
opaque symbol in_and_top_imp_h (p q : Prop) : π (q ∧ (⊤ ⇒ p)) → π (q ∧ p) ≔
begin why3 end;

opaque symbol in_and_top_imp_g (p q : Prop) : π (q ∧ p) → π (q ∧ (⊤ ⇒ p)) ≔
begin why3 end;

// q ∧ (`∀ x : τ num, p)  becomes  q ∧ p
opaque symbol in_and_all_unused_h (p q : Prop) : π (q ∧ (`∀ x : τ num, p)) → π (q ∧ p) ≔
begin why3 end;

opaque symbol in_and_all_unused_g (p q : Prop) : π (q ∧ p) → π (q ∧ (`∀ x : τ num, p)) ≔
begin why3 end;
