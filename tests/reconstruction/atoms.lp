// What the why3 tactic does to the goal before CVC5 sees it. See README.md.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

constant symbol num : Set;
constant symbol zero : τ num;
constant symbol succ : τ num → τ num;
symbol ev : τ num → Prop;

symbol plus : τ num → τ num → τ num;
rule plus zero $n ↪ $n;

symbol two ≔ succ (succ zero);

symbol P : (τ num → Prop) → Prop;

// Rewrite rules and definitions are not sent to Why3: unfold them first.
opaque symbol rule_unfold : π (ev zero) → π (ev (plus zero zero)) ≔
begin simplify plus; why3 end;

opaque symbol def_unfold :
  π (`∀ n, ev n ⇒ ev (succ (succ n))) → π (ev zero) → π (ev two) ≔
begin simplify two; why3 end;

// P is higher-order, so both formulas become the same opaque atom X (they
// are convertible).
opaque symbol opaque_atom :
  π (P (λ x, ev (plus zero x))) → π (P (λ x, ev x)) ≔
begin why3 end;

// cvc5.drv simplifies the goal to true (A ⇒ A → ⊤, then the unused ∃ is
// dropped), so the theorem is π ⊤.
opaque symbol empty_type : π (`∃ n, ev n ⇒ ev n) ≔
begin why3 end;
