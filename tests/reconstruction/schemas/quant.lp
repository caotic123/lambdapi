// Schemas for what relates a goal to the theorem of its translation (see
// README.md): quantifiers whose variable is not used.
//
// A problem NAME_h has a hypothesis that Why3's driver simplifies, and
// NAME_g a goal that it simplifies: the comment gives the rule.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

constant symbol num : Set;
symbol ev : τ num → Prop;

// `∀ x : τ num, p  becomes  p
opaque symbol all_unused_h (p : Prop) : π (`∀ x : τ num, p) → π (p) ≔
begin why3 end;

opaque symbol all_unused_g (p : Prop) : π (p) → π (`∀ x : τ num, p) ≔
begin why3 end;

// `∃ x : τ num, p  becomes  p
opaque symbol ex_unused_h (p : Prop) : π (`∃ x : τ num, p) → π (p) ≔
begin why3 end;

opaque symbol ex_unused_g (p : Prop) : π (p) → π (`∃ x : τ num, p) ≔
begin why3 end;

// `∀ x, `∀ y : τ num, ev x  becomes  `∀ x, ev x
opaque symbol all_drop_h (p : Prop) : π (`∀ x, `∀ y : τ num, ev x) → π (`∀ x, ev x) ≔
begin why3 end;

opaque symbol all_drop_g (p : Prop) : π (`∀ x, ev x) → π (`∀ x, `∀ y : τ num, ev x) ≔
begin why3 end;

// `∃ x, `∃ y : τ num, ev x  becomes  `∃ x, ev x
opaque symbol ex_drop_h (p : Prop) : π (`∃ x, `∃ y : τ num, ev x) → π (`∃ x, ev x) ≔
begin why3 end;

opaque symbol ex_drop_g (p : Prop) : π (`∃ x, ev x) → π (`∃ x, `∃ y : τ num, ev x) ≔
begin why3 end;
