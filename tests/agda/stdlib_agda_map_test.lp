// Tests of stdlib_agda_map.lp:
// 1. each of its seven critical pairs is joinable;
// 2. the rules of the Stdlib for ⊥, ⊤, ∧, ∨ and ∃ hold for the data types
//    of Agda, which checks the rules of its section 3.
require open AgdaTheory.noEta.Base AgdaTheory.Levels agda.logic;
require open Stdlib.Set Stdlib.Prop Stdlib.FOL agda.stdlib_agda_map;

symbol prop0 ≔ prop (s 0ₙ z);
symbol set0 ≔ {|set|} (s 0ₙ z);

// The symbols below stand for the variables of the rules.
symbol X : U prop0;                // a proposition of Agda
symbol Y : U prop0;
symbol d : U set0;                 // a set of Agda
symbol K : El set0 d → U prop0;    // a predicate of Agda

// 1. Critical pairs. A critical pair is a term on which two rules apply, one
//    at the top and one inside. Here the term is π (↑ prop0 C) with C a
//    connective of Agda: π decodes ↑ at the top, which gives El prop0 C, and
//    the rule of ↑ for C applies inside, which gives π F for a formula F of
//    the Stdlib. Each pair has two tests:
//    - the rule of ↑ does give F (only that rule applies to ↑ prop0 C);
//    - the two results, El prop0 C and π F, are convertible.

assert ⊢ ↑ prop0 (⇝ prop0 prop0 X (λ _, Y)) ≡ ↑ prop0 X ⇒ ↑ prop0 Y;
assert ⊢ El prop0 (⇝ prop0 prop0 X (λ _, Y)) ≡ π (↑ prop0 X ⇒ ↑ prop0 Y);

assert ⊢ ↑ prop0 (⇝ set0 prop0 d K) ≡ `∀ x : τ (⇑ set0 d), ↑ prop0 (K x);
assert ⊢ El prop0 (⇝ set0 prop0 d K) ≡ π (`∀ x : τ (⇑ set0 d), ↑ prop0 (K x));

assert ⊢ ↑ prop0 False ≡ ⊥;
assert ⊢ El prop0 False ≡ π (⊥);

assert ⊢ ↑ prop0 True ≡ ⊤;
assert ⊢ El prop0 True ≡ π (⊤);

assert ⊢ ↑ prop0 (And X Y) ≡ ↑ prop0 X ∧ ↑ prop0 Y;
assert ⊢ El prop0 (And X Y) ≡ π (↑ prop0 X ∧ ↑ prop0 Y);

assert ⊢ ↑ prop0 (Or X Y) ≡ ↑ prop0 X ∨ ↑ prop0 Y;
assert ⊢ El prop0 (Or X Y) ≡ π (↑ prop0 X ∨ ↑ prop0 Y);

assert ⊢ ↑ prop0 (Ex d K) ≡ `∃ x : τ (⇑ set0 d), ↑ prop0 (K x);
assert ⊢ El prop0 (Ex d K) ≡ π (`∃ x : τ (⇑ set0 d), ↑ prop0 (K x));

// 2. The rules of the Stdlib, on the propositions that come from Agda,
//    proved with the constructors of Agda and its functions defined by
//    pattern matching. Each one type-checks only if the map sends the data
//    type to the right connective.
symbol w_⊥ₑ (C : U prop0) : π ⊥ → π (↑ prop0 C) ≔ λ h, falseElim C h;

symbol w_⊤ᵢ : π ⊤ ≔ tt;

symbol w_∧ᵢ (A B : U prop0) :
  π (↑ prop0 A) → π (↑ prop0 B) → π (↑ prop0 A ∧ ↑ prop0 B) ≔
  λ x y, conj A B x y;
symbol w_∧ₑ₁ (A B : U prop0) : π (↑ prop0 A ∧ ↑ prop0 B) → π (↑ prop0 A) ≔
  λ h, fst A B h;
symbol w_∧ₑ₂ (A B : U prop0) : π (↑ prop0 A ∧ ↑ prop0 B) → π (↑ prop0 B) ≔
  λ h, snd A B h;

symbol w_∨ᵢ₁ (A B : U prop0) : π (↑ prop0 A) → π (↑ prop0 A ∨ ↑ prop0 B) ≔
  λ x, inl A B x;
symbol w_∨ᵢ₂ (A B : U prop0) : π (↑ prop0 B) → π (↑ prop0 A ∨ ↑ prop0 B) ≔
  λ y, inr A B y;
symbol w_∨ₑ (A B C : U prop0) :
  π (↑ prop0 A ∨ ↑ prop0 B) → (π (↑ prop0 A) → π (↑ prop0 C))
  → (π (↑ prop0 B) → π (↑ prop0 C)) → π (↑ prop0 C) ≔
  λ h f g, orElim A B C h f g;

symbol w_∃ᵢ (a : U set0) (P : El set0 a → U prop0) (x : El set0 a) :
  π (↑ prop0 (P x)) → π (`∃ x : τ (⇑ set0 a), ↑ prop0 (P x)) ≔
  λ h, intro a P x h;
symbol w_∃ₑ (a : U set0) (P : El set0 a → U prop0) (C : U prop0) :
  π (`∃ x : τ (⇑ set0 a), ↑ prop0 (P x))
  → (Π x : El set0 a, π (↑ prop0 (P x)) → π (↑ prop0 C)) → π (↑ prop0 C) ≔
  λ h f, exElim a P C h f;
