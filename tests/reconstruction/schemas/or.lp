// Schemas for what relates a goal to the theorem of its translation (see
// README.md): disjunction.
//
// A problem NAME_h has a hypothesis that Why3's driver simplifies, and
// NAME_g a goal that it simplifies: the comment gives the rule.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

// ⊤ ∨ p  becomes  ⊤
opaque symbol top_or_h (p : Prop) : π (⊤ ∨ p) → π (⊤) ≔
begin why3 end;

opaque symbol top_or_g (p : Prop) : π (⊤) → π (⊤ ∨ p) ≔
begin why3 end;

// p ∨ ⊤  becomes  ⊤
opaque symbol or_top_h (p : Prop) : π (p ∨ ⊤) → π (⊤) ≔
begin why3 end;

opaque symbol or_top_g (p : Prop) : π (⊤) → π (p ∨ ⊤) ≔
begin why3 end;

// ⊥ ∨ p  becomes  p
opaque symbol bot_or_h (p : Prop) : π (⊥ ∨ p) → π (p) ≔
begin why3 end;

opaque symbol bot_or_g (p : Prop) : π (p) → π (⊥ ∨ p) ≔
begin why3 end;

// p ∨ ⊥  becomes  p
opaque symbol or_bot_h (p : Prop) : π (p ∨ ⊥) → π (p) ≔
begin why3 end;

opaque symbol or_bot_g (p : Prop) : π (p) → π (p ∨ ⊥) ≔
begin why3 end;

// p ∨ p  becomes  p
opaque symbol or_same_h (p : Prop) : π (p ∨ p) → π (p) ≔
begin why3 end;

opaque symbol or_same_g (p : Prop) : π (p) → π (p ∨ p) ≔
begin why3 end;
