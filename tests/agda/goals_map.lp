// The statements of goals.lp, as Agda2Dedukti prints them, closed through
// stdlib_agda_map.lp. For each statement X:
// - X_s is the formula that ↑ computes from it, stated in the Stdlib alone
//   and proved by the why3 tactic;
// - X is the Agda statement, and X_s is a term of that type by conversion:
//   no proof relates the two logics.
// The why3 tactic does not start from the Agda statement yet, so X_s is
// written by hand here.
require open AgdaTheory.noEta.Base AgdaTheory.Levels agda.logic;
require open Stdlib.Set Stdlib.Prop Stdlib.FOL agda.stdlib_agda_map;

prover "CVC5";
prover_timeout 10;

opaque symbol id_s (a : Prop) :
  π (a ⇒ a) ≔
begin why3 end;
symbol id : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) p (λ _, p)))) ≔
  λ p, id_s (↑ (prop (s 0ₙ z)) p);

opaque symbol mp_s (a b : Prop) :
  π ((a ⇒ b) ⇒ a ⇒ b) ≔
begin why3 end;
symbol mp : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ q, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) p (λ _, q)) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) p (λ _, q)))))))) ≔
  λ p q, mp_s (↑ (prop (s 0ₙ z)) p) (↑ (prop (s 0ₙ z)) q);

opaque symbol allMp_s (a : Set) (p q : τ a → Prop) :
  π ((`∀ x, p x ⇒ q x) ⇒ (`∀ x, p x) ⇒ (`∀ x, q x)) ≔
begin why3 end;
symbol allMp : El (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (P x) (λ _, (Q x))))) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (P x))) (λ _, (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (Q x))))))) ≔
  allMp_s (⇑ ({|set|} (s 0ₙ z)) D) (λ x, ↑ (prop (s 0ₙ z)) (P x)) (λ x, ↑ (prop (s 0ₙ z)) (Q x));

opaque symbol inst_s (a : Set) (p : τ a → Prop) (c : τ a) :
  π ((`∀ x, p x) ⇒ p c) ≔
begin why3 end;
symbol inst : El (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (P x))) (λ _, (P (f a)))) ≔
  inst_s (⇑ ({|set|} (s 0ₙ z)) D) (λ x, ↑ (prop (s 0ₙ z)) (P x)) (f a);

opaque symbol andElim_s (a b : Prop) :
  π ((a ∧ b) ⇒ a) ≔
begin why3 end;
symbol andElim : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ q, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (And p q) (λ _, p)))))) ≔
  λ p q, andElim_s (↑ (prop (s 0ₙ z)) p) (↑ (prop (s 0ₙ z)) q);

opaque symbol orIntro_s (a b : Prop) :
  π (a ⇒ (a ∨ b)) ≔
begin why3 end;
symbol orIntro : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ q, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) p (λ _, (Or p q))))))) ≔
  λ p q, orIntro_s (↑ (prop (s 0ₙ z)) p) (↑ (prop (s 0ₙ z)) q);

opaque symbol mt_s (a b : Prop) :
  π ((a ⇒ b) ⇒ ¬ b ⇒ ¬ a) ≔
begin why3 end;
symbol mt : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ q, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) p (λ _, q)) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (Not q) (λ _, (Not p))))))))) ≔
  λ p q, mt_s (↑ (prop (s 0ₙ z)) p) (↑ (prop (s 0ₙ z)) q);

opaque symbol exMono_s (a : Set) (p q : τ a → Prop) :
  π ((`∀ x, p x ⇒ q x) ⇒ (`∃ x, p x) ⇒ (`∃ x, q x)) ≔
begin why3 end;
symbol exMono : El (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (P x) (λ _, (Q x))))) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (Ex D P) (λ _, (Ex D Q))))) ≔
  exMono_s (⇑ ({|set|} (s 0ₙ z)) D) (λ x, ↑ (prop (s 0ₙ z)) (P x)) (λ x, ↑ (prop (s 0ₙ z)) (Q x));

opaque symbol exIntro_s (a : Set) (p : τ a → Prop) (c : τ a) :
  π (p c ⇒ (`∃ x, p x)) ≔
begin why3 end;
symbol exIntro : El (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (P a) (λ _, (Ex D P))) ≔
  exIntro_s (⇑ ({|set|} (s 0ₙ z)) D) (λ x, ↑ (prop (s 0ₙ z)) (P x)) a;
