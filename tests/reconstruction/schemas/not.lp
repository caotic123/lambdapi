// Schemas for what relates a goal to the theorem of its translation (see
// README.md): negation.
//
// A problem NAME_h has a hypothesis that Why3's driver simplifies, and
// NAME_g a goal that it simplifies: the comment gives the rule.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

// ¬ ⊤  becomes  ⊥
opaque symbol not_top_h (p : Prop) : π (¬ ⊤) → π (⊥) ≔
begin why3 end;

opaque symbol not_top_g (p : Prop) : π (⊥) → π (¬ ⊤) ≔
begin why3 end;

// ¬ ⊥  becomes  ⊤
opaque symbol not_bot_h (p : Prop) : π (¬ ⊥) → π (⊤) ≔
begin why3 end;

opaque symbol not_bot_g (p : Prop) : π (⊤) → π (¬ ⊥) ≔
begin why3 end;

// ¬ ¬ p  becomes  p
opaque symbol not_not_h (p : Prop) : π (¬ ¬ p) → π (p) ≔
begin why3 end;

opaque symbol not_not_g (p : Prop) : π (p) → π (¬ ¬ p) ≔
begin why3 end;
