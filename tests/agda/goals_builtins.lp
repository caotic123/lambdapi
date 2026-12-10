// The statements of goals.lp written with the builtins of why3_map.lp, as
// the why3 tactic of today needs them: variables of type Prop' are
// parameters, and the body of a quantifier is an abstraction. Each one has
// the type of the statement of goals.lp, up to the η-expansion of Ex D P.
require open AgdaTheory.noEta.Base AgdaTheory.Levels agda.logic agda.why3_map;

prover "CVC5";
prover_timeout 10;

// id : (p : Prop) → p → p
opaque symbol id (p : Prop') : Prf' (imp p p) ≔
begin why3 end;

// mp : (p q : Prop) → (p → q) → p → q
opaque symbol mp (p q : Prop') : Prf' (imp (imp p q) (imp p q)) ≔
begin why3 end;

// allMp : ((x : D) → P x → Q x) → ((x : D) → P x) → (x : D) → Q x
opaque symbol allMp : Prf' (imp (all D (λ x, imp (P x) (Q x)))
    (imp (all D (λ x, P x)) (all D (λ x, Q x)))) ≔
begin why3 end;

// inst : ((x : D) → P x) → P (f a)
opaque symbol inst : Prf' (imp (all D (λ x, P x)) (P (f a))) ≔
begin why3 end;

// andElim : (p q : Prop) → And p q → p
opaque symbol andElim (p q : Prop') : Prf' (imp (And p q) p) ≔
begin why3 end;

// orIntro : (p q : Prop) → p → Or p q
opaque symbol orIntro (p q : Prop') : Prf' (imp p (Or p q)) ≔
begin why3 end;

// mt : (p q : Prop) → (p → q) → Not q → Not p
opaque symbol mt (p q : Prop') : Prf' (imp (imp p q) (imp (Not q) (Not p))) ≔
begin why3 end;

// exMono : ((x : D) → P x → Q x) → Ex D P → Ex D Q
opaque symbol exMono : Prf' (imp (all D (λ x, imp (P x) (Q x)))
    (imp (Ex D (λ x, P x)) (Ex D (λ x, Q x)))) ≔
begin why3 end;

// exIntro : P a → Ex D P
opaque symbol exIntro : Prf' (imp (P a) (Ex D (λ x, P x))) ≔
begin why3 end;
