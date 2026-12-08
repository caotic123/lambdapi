// Debug library (see ../README.md): names. The printer of Why3 renames
// what SMT-LIB cannot write, and Carcara gives its own names to the steps
// of a proof (a0, t1, hGoal), so each problem has names that may clash or
// change. The symbols are global symbols of this file.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

constant symbol dom : Set;

// Plain names, for the rest of each problem.
constant symbol k0 : τ dom;
constant symbol nx : τ dom → τ dom;
symbol ok : τ dom → Prop;
symbol fine : τ dom → Prop;

// Names of SMT-LIB.
constant symbol true : τ dom;
symbol not : τ dom → Prop;
symbol distinct : τ dom → Prop;
constant symbol ite : τ dom → τ dom → τ dom;

// Names with a quote, a dash or a digit.
constant symbol zero' : τ dom;
constant symbol succ' : τ dom → τ dom;
symbol ev' : τ dom → Prop;
symbol is-ok : τ dom → Prop;
symbol p0 : τ dom → Prop;

// Names that are not ASCII.
constant symbol σ : Set;
constant symbol α : τ σ;
constant symbol φ : τ σ → τ σ;
symbol Ψ : τ σ → Prop;
symbol ≼ : τ σ → τ σ → Prop;
notation ≼ infix 20;

// Names of Carcara's library (R is a type of alethe.core) and of Alethe.
symbol R : τ dom → Prop;
symbol cl : τ dom → Prop;

// A long name.
symbol a_predicate_with_a_very_long_name_that_goes_on_and_on_for_a_while :
  τ dom → Prop;

// Names of SMT-LIB.

opaque symbol smt_const : π (ok true) → π (ok true ∨ fine true) ≔
begin why3 end;

opaque symbol smt_pred : π (not k0) → π (not k0 ∨ distinct k0) ≔
begin why3 end;

opaque symbol smt_fun :
  π (`∀ x, ok x ⇒ ok (ite x x)) → π (ok k0) → π (ok (ite k0 k0)) ≔
begin why3 end;

opaque symbol smt_vars (and or : Prop) : π and → π or → π (and ∧ or) ≔
begin why3 end;

// Names that Why3 rewrites.

opaque symbol quotes :
  π (`∀ n, ev' n ⇒ ev' (succ' (succ' n))) → π (ev' zero') →
  π (ev' (succ' (succ' zero'))) ≔
begin why3 end;

opaque symbol dash_sym : π (is-ok k0) → π (is-ok k0 ∨ ok k0) ≔
begin why3 end;

opaque symbol dash_vars (p-q p! : Prop) : π (p-q ⇒ p!) → π p-q → π p! ≔
begin why3 end;

opaque symbol escaped ({|my prop|} {|x.y|} : Prop) :
  π {|my prop|} → π ({|my prop|} ⇒ {|x.y|}) → π {|x.y|} ≔
begin why3 end;

opaque symbol greek : π (Ψ α) → π (`∀ x, Ψ x ⇒ Ψ (φ x)) → π (Ψ (φ (φ α))) ≔
begin why3 end;

opaque symbol infix_name :
  π (`∀ x, `∀ y, `∀ z, (x ≼ y ∧ y ≼ z) ⇒ x ≼ z) →
  π (α ≼ φ α) → π (φ α ≼ φ (φ α)) → π (α ≼ φ (φ α)) ≔
begin why3 end;

// Names that Why3 keeps.

// p0 is a symbol, and Why3 calls p1 the second p.
opaque symbol digits (p p1 p2 : Prop) :
  π (p0 k0) → π (p ⇒ p1) → π (p1 ⇒ p2) → π p → π (p2 ∧ p0 k0) ≔
begin why3 end;

opaque symbol cases (q Q : Prop) : π q → π (q ⇒ Q) → π Q ≔
begin why3 end;

opaque symbol long_name :
  π (a_predicate_with_a_very_long_name_that_goes_on_and_on_for_a_while k0) →
  π (`∃ x, a_predicate_with_a_very_long_name_that_goes_on_and_on_for_a_while x) ≔
begin why3 end;

// Names of the steps of a translation, for variables.
opaque symbol step_vars (a0 a1 t1 t2 : Prop) :
  π (a0 ⇒ a1) → π (a1 ⇒ t1) → π (t1 ⇒ t2) → π a0 → π t2 ≔
begin why3 end;

// The same names, for hypotheses.
opaque symbol step_hyps (p q r : Prop) : π (p ⇒ q) → π (q ⇒ r) → π p → π r ≔
begin assume p q r a0 a1 t1; why3 end;

opaque symbol goal_var (hGoal : Prop) : π (¬ ¬ hGoal) → π hGoal ≔
begin why3 end;

opaque symbol goal_hyp (p : Prop) : π (¬ ¬ p) → π p ≔
begin assume p hGoal; why3 end;

// Names of Carcara's library and of Alethe, for symbols and for variables.
opaque symbol library_type : π (`∀ x, R x ⇒ ok x) → π (R k0) → π (ok k0) ≔
begin why3 end;

opaque symbol alethe_cl : π (cl k0) → π (cl k0 ∨ ok k0) ≔
begin why3 end;

opaque symbol library_vars (o x Clause : Prop) :
  π (o ⇒ x) → π (x ⇒ Clause) → π o → π Clause ≔
begin why3 end;

// A variable of the goal and a bound variable with the same name.
opaque symbol shadowed (x : Prop) :
  π x → π (`∀ x, ok x) → π (x ∧ ok k0) ≔
begin why3 end;

// Bound variables with the names of steps, and the same name twice.
opaque symbol bound_names :
  π (`∀ a0, ok a0 ⇒ fine a0) → π (`∀ t1, ok t1) → π (`∀ a0, fine a0) ≔
begin why3 end;

opaque symbol bound_twice :
  π (`∀ x, ok x ⇒ (`∀ x, fine x)) → π (`∃ x, ok x) → π (`∀ x, fine x) ≔
begin why3 end;
