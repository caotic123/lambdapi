// Debug library (see ../README.md): the propositional problems of
// F. J. Pelletier, "Seventy-five problems for testing automatic theorem
// provers", J. Automated Reasoning 2, 1986, with their numbers.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

opaque symbol pel1 (p q : Prop) : π ((p ⇒ q) ⇔ (¬ q ⇒ ¬ p)) ≔
begin why3 end;

opaque symbol pel2 (p : Prop) : π (¬ ¬ p ⇔ p) ≔
begin why3 end;

opaque symbol pel3 (p q : Prop) : π (¬ (p ⇒ q) ⇒ (q ⇒ p)) ≔
begin why3 end;

opaque symbol pel4 (p q : Prop) : π ((¬ p ⇒ q) ⇔ (¬ q ⇒ p)) ≔
begin why3 end;

opaque symbol pel5 (p q r : Prop) :
  π (((p ∨ q) ⇒ (p ∨ r)) ⇒ (p ∨ (q ⇒ r))) ≔
begin why3 end;

opaque symbol pel6 (p : Prop) : π (p ∨ ¬ p) ≔
begin why3 end;

opaque symbol pel7 (p : Prop) : π (p ∨ ¬ ¬ ¬ p) ≔
begin why3 end;

opaque symbol pel8 (p q : Prop) : π (((p ⇒ q) ⇒ p) ⇒ p) ≔
begin why3 end;

opaque symbol pel9 (p q : Prop) :
  π (((p ∨ q) ∧ (¬ p ∨ q) ∧ (p ∨ ¬ q)) ⇒ ¬ (¬ p ∨ ¬ q)) ≔
begin why3 end;

opaque symbol pel10 (p q r : Prop) :
  π (q ⇒ r) → π (r ⇒ (p ∧ q)) → π (p ⇒ (q ∨ r)) → π (p ⇔ q) ≔
begin why3 end;

opaque symbol pel11 (p : Prop) : π (p ⇔ p) ≔
begin why3 end;

opaque symbol pel12 (p q r : Prop) :
  π (((p ⇔ q) ⇔ r) ⇔ (p ⇔ (q ⇔ r))) ≔
begin why3 end;

opaque symbol pel13 (p q r : Prop) :
  π ((p ∨ (q ∧ r)) ⇔ ((p ∨ q) ∧ (p ∨ r))) ≔
begin why3 end;

opaque symbol pel14 (p q : Prop) :
  π ((p ⇔ q) ⇔ ((q ∨ ¬ p) ∧ (¬ q ∨ p))) ≔
begin why3 end;

opaque symbol pel15 (p q : Prop) : π ((p ⇒ q) ⇔ (¬ p ∨ q)) ≔
begin why3 end;

opaque symbol pel16 (p q : Prop) : π ((p ⇒ q) ∨ (q ⇒ p)) ≔
begin why3 end;

opaque symbol pel17 (p q r s : Prop) :
  π (((p ∧ (q ⇒ r)) ⇒ s) ⇔ ((¬ p ∨ q ∨ s) ∧ (¬ p ∨ ¬ r ∨ s))) ≔
begin why3 end;
