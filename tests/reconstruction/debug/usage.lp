// Debug library (see ../README.md): the ways the tactic is called: named
// hypotheses, local variables, several calls in a proof, definitions,
// rewriting rules, and contexts with something that is not first-order.
// The calls that stop lambdapi are in fatal/.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

// A predicate with a definition, and one with a rewriting rule.
symbol both x ≔ P x ∧ Q x;
symbol twice : τ ind → Prop;
rule twice $x ↪ P $x ∧ P (f $x);

// The hypotheses and the variables are named by the user.
opaque symbol named (p q : Prop) : π (p ⇒ q) → π p → π q ≔
begin assume p q hpq hp; why3 end;

// Only some of them are introduced.
opaque symbol half_named (p q : Prop) : π (p ⇒ q) → π p → π q ≔
begin assume p q hpq; why3 end;

// Variables of a sort in the context.
opaque symbol local_vars (x y : τ ind) :
  π (E x y) → π (`∀ z, E x z ⇒ L z z) → π (L y y) ≔
begin why3 end;

// A product over a variable in the goal.
opaque symbol goal_prod : Π x : τ ind, π (P x) → π (P x ∨ Q x) ≔
begin why3 end;

// A product over a variable after a premise.
opaque symbol prod_after : π (`∀ x, P x) → Π y : τ ind, π (P y) ≔
begin why3 end;

// An implicit argument.
opaque symbol implicit [x : τ ind] (y : τ ind) :
  π (E x y) → π (E x y ∨ E y x) ≔
begin why3 end;

// Two calls in one proof, one for each subgoal.
opaque symbol two_calls (p q : Prop) : π p → π q → π (p ∧ q) ≔
begin
  assume p q hp hq; apply ∧ᵢ
  { why3 }
  { why3 }
end;

// A call for an intermediate statement, which the next call uses.
opaque symbol with_have (p q r : Prop) : π (p ⇒ q) → π (q ⇒ r) → π p → π r ≔
begin
  assume p q r hpq hqr hp;
  have hq : π q
  { why3 };
  why3
end;

// A call after other tactics: the goal is P a.
opaque symbol after_apply : π (`∀ x, Q x ⇒ P x) → π (Q a) → π (P a ∧ ⊤) ≔
begin
  assume h1 h2; apply ∧ᵢ
  { why3 }
  { apply ⊤ᵢ }
end;

// A definition in the goal, unfolded by simplify before the call.
opaque symbol simplified : π (P a) → π (Q a) → π (both a) ≔
begin assume h1 h2; simplify; why3 end;

// A definition in the context.
opaque symbol with_set : π (P (f a)) → π (`∃ x, P x) ≔
begin assume h; set y ≔ f a; why3 end;

// Variables that are not first-order, and that the problem does not use.
opaque symbol unused_fun (u : τ ind → τ ind) (p : Prop) : π p → π p ≔
begin why3 end;

opaque symbol unused_pred (A : τ ind → Prop) (p : Prop) : π p → π p ≔
begin why3 end;

opaque symbol unused_set (s : Set) (p : Prop) : π p → π p ≔
begin why3 end;

// Variables that are not first-order, and that the problem uses.
opaque symbol pred_var (A : τ ind → Prop) : π (`∀ x, A x) → π (A a) ≔
begin why3 end;

opaque symbol fun_var (u : τ ind → τ ind) :
  π (`∀ x, P x ⇒ P (u x)) → π (P a) → π (P (u (u a))) ≔
begin why3 end;

// A hypothesis that the problem does not use and that mentions a function
// variable.
opaque symbol unused_ho_hyp (u : τ ind → τ ind) (p : Prop) :
  π (`∀ x, P (u x)) → π p → π p ≔
begin why3 end;

// Hypotheses whose type is a product: the normal forms of π (p ⇒ q) and
// of π (`∀ x, P x).
opaque symbol hyp_arrow (p q : Prop) : (π p → π q) → π p → π q ≔
begin why3 end;

opaque symbol hyp_prod : (Π x : τ ind, π (P x)) → π (P a) ≔
begin why3 end;

opaque symbol hyp_mixed :
  (Π x : τ ind, π (P x) → π (Q x)) → π (P a) → π (Q a) ≔
begin why3 end;

// After simplify, the hypotheses of the goal are such products.
opaque symbol hyp_simplified (p q : Prop) :
  π ((p ⇒ q) ⇒ (`∀ x, P x ⇒ p) ⇒ P a ⇒ q) ≔
begin simplify; why3 end;
