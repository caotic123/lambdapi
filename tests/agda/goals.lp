// The postulated statements of logic.agda as Agda2Dedukti prints their
// types (see logic.lp), each one as a goal for the why3 tactic.
require open AgdaTheory.noEta.Base AgdaTheory.Levels agda.logic agda.why3_map;

prover "CVC5";
prover_timeout 10;

// id : (p : Prop) → p → p
opaque symbol id : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) p (λ _, p)))) ≔
begin why3 end;

// mp : (p q : Prop) → (p → q) → p → q
opaque symbol mp : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ q, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) p (λ _, q)) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) p (λ _, q)))))))) ≔
begin why3 end;

// allMp : ((x : D) → P x → Q x) → ((x : D) → P x) → (x : D) → Q x
opaque symbol allMp : El (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (P x) (λ _, (Q x))))) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (P x))) (λ _, (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (Q x))))))) ≔
begin why3 end;

// inst : ((x : D) → P x) → P (f a)
opaque symbol inst : El (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (P x))) (λ _, (P (f a)))) ≔
begin why3 end;

// andElim : (p q : Prop) → And p q → p
opaque symbol andElim : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ q, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (And p q) (λ _, p)))))) ≔
begin why3 end;

// orIntro : (p q : Prop) → p → Or p q
opaque symbol orIntro : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ q, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) p (λ _, (Or p q))))))) ≔
begin why3 end;

// mt : (p q : Prop) → (p → q) → Not q → Not p
opaque symbol mt : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ p, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ q, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) p (λ _, q)) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (Not q) (λ _, (Not p))))))))) ≔
begin why3 end;

// exMono : ((x : D) → P x → Q x) → Ex D P → Ex D Q
opaque symbol exMono : El (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) D (λ x, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (P x) (λ _, (Q x))))) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (Ex D P) (λ _, (Ex D Q))))) ≔
begin why3 end;

// exIntro : P a → Ex D P
opaque symbol exIntro : El (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (P a) (λ _, (Ex D P))) ≔
begin why3 end;
