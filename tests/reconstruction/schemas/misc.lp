// Schemas for what relates a goal to the theorem of its translation (see
// README.md): no simplification. What differs is how the task is built
// or encoded.
//
// A problem NAME_h has a hypothesis that Why3's driver simplifies, and
// NAME_g a goal that it simplifies: the comment gives the rule.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

constant symbol num : Set;
symbol ev : τ num → Prop;

// The same hypothesis twice. CVC5 prints one assumption for both.
opaque symbol hyp_twice (p : Prop) : π (p) → π (p) → π (p) ≔
begin why3 end;

// Two hypotheses that are the same after simplification.
opaque symbol hyp_twice_simp (p : Prop) : π (p) → π (¬ ¬ p) → π (p) ≔
begin why3 end;

// A hypothesis that is the negation of the goal.
opaque symbol hyp_not_goal (p : Prop) : π (¬ p) → π (¬ p ⇒ p) → π (p) ≔
begin why3 end;

// A hypothesis that the proof does not use.
opaque symbol hyp_unused (p q : Prop) : π (q) → π (p) → π (p) ≔
begin why3 end;

// A hypothesis that is ⊤.
opaque symbol hyp_top (p : Prop) : π (⊤) → π (p) → π (p) ≔
begin why3 end;

// No hypothesis.
opaque symbol no_hyp (p : Prop) : π (p ∨ ¬ p) ≔
begin why3 end;

// The goal is ⊥.
opaque symbol goal_bot (p : Prop) : π (p) → π (¬ p) → π (⊥) ≔
begin why3 end;

// An equivalence, which is an equality in SMT-LIB.
opaque symbol iff_hyp (p q : Prop) : π (p ⇔ q) → π (p) → π (q) ≔
begin why3 end;

// The same, in the goal.
opaque symbol iff_goal (p q : Prop) : π (p ⇒ q) → π (q ⇒ p) → π (p ⇔ q) ≔
begin why3 end;

// A negation in the goal.
opaque symbol not_goal (p q : Prop) : π (p ⇒ q) → π (¬ q) → π (¬ p) ≔
begin why3 end;

// A universal quantifier in the goal.
opaque symbol all_goal : π (`∀ x, ev x) → π (`∀ y, ev y) ≔
begin why3 end;

// An existential quantifier in the goal.
opaque symbol ex_goal (c : τ num) : π (ev c) → π (`∃ x, ev x) ≔
begin why3 end;

// An existential quantifier in a hypothesis.
opaque symbol ex_hyp (p : Prop) : π (`∃ x, ev x) → π (`∀ x, ev x ⇒ p) → π (p) ≔
begin why3 end;
