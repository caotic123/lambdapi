// First-order problems for the reconstruction pipeline. See README.md.
//
// The sort num and the symbols zero, succ, ev are global symbols of this
// file.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

constant symbol num : Set;
constant symbol zero : τ num;
constant symbol succ : τ num → τ num;
symbol ev : τ num → Prop;

// Global symbols only.

opaque symbol ground : π (ev zero) → π (ev zero) ≔
begin why3 end;

opaque symbol ex3b :
  π (`∀ n, ev n ⇒ ev (succ (succ n))) → π (ev zero) →
  π (ev (succ (succ zero))) ≔
begin why3 end;

opaque symbol ex2 (q : Prop) :
  π (ev zero) → π (`∀ n, ev n ⇒ ev (succ (succ n))) →
  π (ev (succ (succ zero)) ∧ (q ⇒ q)) ≔
begin why3 end;

opaque symbol uf (A : τ num → Prop) :
  π (`∀ x, A x ⇒ A (succ x)) → π (A zero) → π (A (succ (succ zero))) ≔
begin why3 end;

// The same with a function variable.
opaque symbol fun_var (f : τ num → τ num) (A : τ num → Prop) (c : τ num) :
  π (`∀ x, A x ⇒ A (f x)) → π (A c) → π (A (f (f c))) ≔
begin why3 end;

// Predicate variables over the global sort.

opaque symbol inst (A : τ num → Prop) (c : τ num) :
  π (`∀ x, A x) → π (A c) ≔
begin why3 end;

opaque symbol ex_intro (A : τ num → Prop) (c : τ num) :
  π (A c) → π (`∃ x, A x) ≔
begin why3 end;

opaque symbol all_mp (A B : τ num → Prop) :
  π (`∀ x, A x ⇒ B x) → π (`∀ x, A x) → π (`∀ x, B x) ≔
begin why3 end;

opaque symbol ex_mono (A B : τ num → Prop) :
  π (`∃ x, A x) → π (`∀ x, A x ⇒ B x) → π (`∃ x, B x) ≔
begin why3 end;

opaque symbol all_premise (A : τ num → Prop) (q : Prop) :
  π ((`∀ x, A x) ⇒ q) → π (`∀ x, A x) → π q ≔
begin why3 end;

opaque symbol all_swap (R : τ num → τ num → Prop) :
  π (`∀ x, `∀ y, R x y) → π (`∀ y, `∀ x, R x y) ≔
begin why3 end;

// After skolemization, no ground term triggers E-matching: CVC5 proves it
// by enumeration (--enum-inst).
opaque symbol ex_all (R : τ num → τ num → Prop) :
  π (`∃ x, `∀ y, R x y) → π (`∀ y, `∃ x, R x y) ≔
begin why3 end;

// Classical only.

opaque symbol not_all (A : τ num → Prop) :
  π (¬ (`∀ x, A x)) → π (`∃ x, ¬ A x) ≔
begin why3 end;

opaque symbol dns (A : τ num → Prop) :
  π (`∀ x, ¬ ¬ A x) → π (¬ ¬ (`∀ x, A x)) ≔
begin why3 end;
