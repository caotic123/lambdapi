{-# OPTIONS --prop #-}
-- Logic in Agda's universe Prop, and statements for the why3 tactic.
-- logic.lp is its translation as Agda2Dedukti prints it (--dk --lp), with
-- each postulated statement turned into a goal.
module logic where

data False : Prop where

data True : Prop where
  tt : True

data And (A B : Prop) : Prop where
  conj : A → B → And A B

data Or (A B : Prop) : Prop where
  inl : A → Or A B
  inr : B → Or A B

Not : Prop → Prop
Not A = A → False

data Ex (A : Set) (P : A → Prop) : Prop where
  intro : (a : A) → P a → Ex A P

-- Eliminations, for the proofs that relate these connectives to the ones
-- of the why3 tactic (transport.lp).
fst : {A B : Prop} → And A B → A
fst (conj a b) = a

snd : {A B : Prop} → And A B → B
snd (conj a b) = b

orElim : {A B C : Prop} → Or A B → (A → C) → (B → C) → C
orElim (inl a) f g = f a
orElim (inr b) f g = g b

falseElim : {C : Prop} → False → C
falseElim ()

exElim : {A : Set} {P : A → Prop} {C : Prop} → Ex A P → ((a : A) → P a → C) → C
exElim (intro a p) f = f a p

postulate
  D : Set
  a : D
  f : D → D
  P Q : D → Prop
  R : D → D → Prop

postulate
  -- implication and quantification only (products)
  id       : (p : Prop) → p → p
  mp       : (p q : Prop) → (p → q) → p → q
  allMp    : ((x : D) → P x → Q x) → ((x : D) → P x) → (x : D) → Q x
  inst     : ((x : D) → P x) → P (f a)
  -- connectives that are data types
  andElim  : (p q : Prop) → And p q → p
  orIntro  : (p q : Prop) → p → Or p q
  mt       : (p q : Prop) → (p → q) → Not q → Not p
  exMono   : ((x : D) → P x → Q x) → Ex D P → Ex D Q
  exIntro  : P a → Ex D P
