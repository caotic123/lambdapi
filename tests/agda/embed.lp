// Replay side of the mapping: the proofs that Carcara translates are about
// the logic of the Stdlib. Three functions relate it to the Agda encoding,
// each one with the rule that decodes it:
// - ι and ↑ see a set and a proposition of Agda from the Stdlib (the atoms
//   and the sorts of the problem sent to the prover);
// - ↓ sees a proposition of the Stdlib from Agda, so that a function of Agda
//   defined by pattern matching (orElim, falseElim, exElim) can conclude a
//   proposition of the Stdlib.
require open AgdaTheory.noEta.Base AgdaTheory.Levels agda.logic;
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;

symbol ι : U ({|set|} (s 0ₙ z)) → Set;
rule τ (ι $a) ↪ El ({|set|} (s 0ₙ z)) $a;
symbol ↑ : U (prop (s 0ₙ z)) → Prop;
rule π (↑ $A) ↪ El (prop (s 0ₙ z)) $A;
symbol ↓ : Prop → U (prop (s 0ₙ z));
rule El (prop (s 0ₙ z)) (↓ $p) ↪ π $p;

prover "CVC5";
prover_timeout 10;

// Stand-ins for what the tactic would build from D, P and Q: the tactic of
// today reads a predicate only if its type is written τ _ → Prop, and it
// crashes on a sort with arguments (ι D).
constant symbol D° : Set; rule τ D° ↪ El ({|set|} (s 0ₙ z)) D;
constant symbol P° : τ D° → Prop; rule π (P° $x) ↪ El (prop (s 0ₙ z)) (P $x);
constant symbol Q° : τ D° → Prop; rule π (Q° $x) ↪ El (prop (s 0ₙ z)) (Q $x);

// Products only: the theorem about the Stdlib has the type of the Agda
// statement, so it closes the goal as it is.
opaque symbol allMp_s :
  π ((`∀ x : τ D°, P° x ⇒ Q° x) ⇒ (`∀ x : τ D°, P° x) ⇒ (`∀ x : τ D°, Q° x)) ≔
begin why3 end;
opaque symbol allMp : El (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (P x) (λ _, (Q x))))) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (P x))) (λ _, (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (Q x))))))) ≔ allMp_s;

// Data types: the theorem is about ∧, the Agda statement about And, and
// the two are not convertible. Each connective needs two proofs. One uses
// the constructors of Agda and the elimination of the Stdlib, the other one
// the constructors of the Stdlib and the function of Agda that eliminates
// the data type (fst, snd, orElim, falseElim, exElim in logic.agda).
opaque symbol top_to : El (prop (s 0ₙ z)) True → π ⊤ ≔ λ _, ⊤ᵢ;
opaque symbol top_from : π ⊤ → El (prop (s 0ₙ z)) True ≔ λ _, tt;

opaque symbol bot_to : El (prop (s 0ₙ z)) False → π ⊥ ≔ λ h, falseElim (↓ ⊥) h;
opaque symbol bot_from : π ⊥ → El (prop (s 0ₙ z)) False ≔ λ h, ⊥ₑ [↑ False] h;

opaque symbol and_to (A B : U (prop (s 0ₙ z))) : El (prop (s 0ₙ z)) (And A B) → π (↑ A ∧ ↑ B) ≔
  λ h, ∧ᵢ [↑ A] [↑ B] (fst A B h) (snd A B h);
opaque symbol and_from (A B : U (prop (s 0ₙ z))) : π (↑ A ∧ ↑ B) → El (prop (s 0ₙ z)) (And A B) ≔
  λ h, conj A B (∧ₑ₁ h) (∧ₑ₂ h);

opaque symbol or_to (A B : U (prop (s 0ₙ z))) : El (prop (s 0ₙ z)) (Or A B) → π (↑ A ∨ ↑ B) ≔
  λ h, orElim A B (↓ (↑ A ∨ ↑ B)) h
         (λ a, ∨ᵢ₁ [↑ A] [↑ B] a) (λ b, ∨ᵢ₂ [↑ A] [↑ B] b);
opaque symbol or_from (A B : U (prop (s 0ₙ z))) : π (↑ A ∨ ↑ B) → El (prop (s 0ₙ z)) (Or A B) ≔
  λ h, ∨ₑ [↑ A] [↑ B] [↑ (Or A B)] h (λ a, inl A B a) (λ b, inr A B b);

opaque symbol ex_to (a : U ({|set|} (s 0ₙ z))) (P : El ({|set|} (s 0ₙ z)) a → U (prop (s 0ₙ z))) : El (prop (s 0ₙ z)) (Ex a P) → π (`∃ x : τ (ι a), ↑ (P x)) ≔
  λ h, exElim a P (↓ (`∃ x : τ (ι a), ↑ (P x))) h
         (λ x p, ∃ᵢ [ι a] [λ x, ↑ (P x)] x p);
opaque symbol ex_from (a : U ({|set|} (s 0ₙ z))) (P : El ({|set|} (s 0ₙ z)) a → U (prop (s 0ₙ z))) : π (`∃ x : τ (ι a), ↑ (P x)) → El (prop (s 0ₙ z)) (Ex a P) ≔
  λ h, ∃ₑ [ι a] [λ x, ↑ (P x)] h [↑ (Ex a P)] (λ x p, intro a P x p);

// Products need no proof: the two sides are convertible.
opaque symbol imp_to (A B : U (prop (s 0ₙ z))) :
  El (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) A (λ _, B)) → π (↑ A ⇒ ↑ B) ≔ λ h, h;
opaque symbol all_to (a : U ({|set|} (s 0ₙ z))) (P : El ({|set|} (s 0ₙ z)) a → U (prop (s 0ₙ z))) :
  El (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) a P) → π (`∀ x : τ (ι a), ↑ (P x)) ≔ λ h, h;

opaque symbol andElim_s (p q : Prop) : π ((p ∧ q) ⇒ p) ≔
begin why3 end;
opaque symbol andElim : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ q, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (And p q) (λ _, p)))))) ≔
  λ p q h, andElim_s (↑ p) (↑ q) (and_to p q h);

// Not A is A → False, so a negation needs the two proofs about False.
opaque symbol mt_s (p q : Prop) : π ((p ⇒ q) ⇒ ¬ q ⇒ ¬ p) ≔
begin why3 end;
opaque symbol mt : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ q, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) p (λ _, q)) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (Not q) (λ _, (Not p))))))))) ≔
  λ p q f nq x, bot_from (mt_s (↑ p) (↑ q) f (λ y, bot_to (nq y)) x);

opaque symbol exMono_s (a : Set) (p q : τ a → Prop) :
  π ((`∀ x, p x ⇒ q x) ⇒ (`∃ x, p x) ⇒ (`∃ x, q x)) ≔
begin why3 end;
opaque symbol exMono : El (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (P x) (λ _, (Q x))))) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (Ex D P) (λ _, (Ex D Q))))) ≔
  λ f e, ex_from D Q
    (exMono_s (ι D) (λ x, ↑ (P x)) (λ x, ↑ (Q x)) f (ex_to D P e));
