// The logic of logic.agda, in the encoding of Agda2Dedukti, related to the
// logic of the Stdlib by proofs, at level 0, in a form that the why3 tactic
// can use. It has three kinds of declarations, all of them existing commands
// of lambdapi:
//
// 1. "rule", on the function read: the formula of the Stdlib that an Agda
//    proposition is sent to the prover as.
// 2. "coerce_rule": the proofs that turn a proof of one into a proof of the
//    other. Lambdapi applies them by itself, and composes them along the
//    formula, when a term of type π F is given where El _ A is expected.
// 3. "builtin", later: the names by which the tactic finds read and ↑.
//    Lambdapi refuses a builtin whose name is not registered in its code,
//    so the two declarations come with the module that reads them.
//
// With them, an Agda goal El (prop (s 0ₙ z)) A is closed in two steps, where
// F is read A with ↑ written on the atoms:
//
//     have h : π F { why3 };
//     refine h;
//
// Nothing is assumed, and logic.lp can be as Agda2Dedukti prints it (no rule
// is added to TYPE__And and the like):
// - a wrong rule of read gives a formula that no coercion rule converts, so
//   "refine h" fails;
// - a wrong coercion rule gives a term that does not type-check.
//
// What it needs from the Agda file: for each data type, a function that
// eliminates it (fst, snd, orElim, falseElim and exElim in logic.agda).
//
// Limits.
// - Coercions are experimental in lambdapi. They fail on a term that still
//   has unsolved holes, like a definition written with a λ whose type is not
//   given. Inside a proof, the goal and the formula have none.
// - The coercion rules hold in every file that requires this one: lambdapi
//   also inserts these conversions in the terms of the user.
// - The left-hand side of a coercion rule must be written reduced:
//   TYPE__And $A $B, not El _ (And $A $B).
//
// Critical pairs. read has no rule that decodes it, and ⇑, ↑ and ↓ have only
// the rule that decodes them, so no two rewriting rules of this file apply
// on the same term. Coercion rules are not used for conversion: "coerce"
// never stays in a term, it only builds one, which is then type-checked.
require open AgdaTheory.noEta.Base AgdaTheory.Levels agda.logic;
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;

// The sorts and the atoms of the formula of the Stdlib. ⇑ sees a set of Agda
// from the Stdlib, and ↑ a proposition. ↓ sees a proposition of the Stdlib
// from Agda, so that orElim, falseElim and exElim can conclude one. ⇑ and ↑
// take the sort first, like El (see stdlib_agda_map.lp).
symbol ⇑ : Π s : Sort, U s → Set;
rule τ (⇑ ({|set|} (s 0ₙ z)) $a) ↪ El ({|set|} (s 0ₙ z)) $a;

symbol ↑ : Π s : Sort, U s → Prop;
rule π (↑ (prop (s 0ₙ z)) $A) ↪ El (prop (s 0ₙ z)) $A;

symbol ↓ : Prop → U (prop (s 0ₙ z));
rule El (prop (s 0ₙ z)) (↓ $p) ↪ π $p;

// 1. The reading. read A is the formula of the Stdlib for the Agda
//    proposition A. It stays on what it does not know (a variable, P x):
//    there the tactic writes ↑.
symbol read : U (prop (s 0ₙ z)) → Prop;

rule read (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) $A (λ _, $B))
   ↪ read $A ⇒ read $B;
rule read (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) $a $P)
   ↪ `∀ x : τ (⇑ ({|set|} (s 0ₙ z)) $a), read ($P x);
rule read False ↪ ⊥;
rule read True ↪ ⊤;
rule read (And $A $B) ↪ read $A ∧ read $B;
rule read (Or $A $B) ↪ read $A ∨ read $B;
rule read (Ex $a $P)
   ↪ `∃ x : τ (⇑ ({|set|} (s 0ₙ z)) $a), read ($P x);

// 2. The proofs. coerce A B t is the term of type B built from t of type A.

// Products (⇒ and ∀ in both logics): the argument is converted one way and
// the result the other way.
coerce_rule coerce (Π x : $A, $B.[x]) (Π x : $C, $D.[x]) $f
  ↪ λ x : $C, coerce $B.[coerce $C $A x] $D.[x] ($f (coerce $C $A x));

// True and ⊤.
coerce_rule coerce TYPE__True (π ⊤) _ ↪ ⊤ᵢ;
coerce_rule coerce (π ⊤) TYPE__True _ ↪ tt;

// False and ⊥.
coerce_rule coerce TYPE__False (π ⊥) $h ↪ falseElim (↓ ⊥) $h;
coerce_rule coerce (π ⊥) TYPE__False $h
  ↪ ⊥ₑ [↑ (prop (s 0ₙ z)) False] $h;

// And and ∧.
coerce_rule coerce (TYPE__And $A $B) (π ($a ∧ $b)) $h
  ↪ ∧ᵢ [$a] [$b]
      (coerce (El (prop (s 0ₙ z)) $A) (π $a) (fst $A $B $h))
      (coerce (El (prop (s 0ₙ z)) $B) (π $b) (snd $A $B $h));
coerce_rule coerce (π ($a ∧ $b)) (TYPE__And $A $B) $h
  ↪ conj $A $B
      (coerce (π $a) (El (prop (s 0ₙ z)) $A) (∧ₑ₁ [$a] [$b] $h))
      (coerce (π $b) (El (prop (s 0ₙ z)) $B) (∧ₑ₂ [$a] [$b] $h));

// Or and ∨.
coerce_rule coerce (TYPE__Or $A $B) (π ($a ∨ $b)) $h
  ↪ orElim $A $B (↓ ($a ∨ $b)) $h
      (λ x : El (prop (s 0ₙ z)) $A,
         ∨ᵢ₁ [$a] [$b] (coerce (El (prop (s 0ₙ z)) $A) (π $a) x))
      (λ y : El (prop (s 0ₙ z)) $B,
         ∨ᵢ₂ [$a] [$b] (coerce (El (prop (s 0ₙ z)) $B) (π $b) y));
coerce_rule coerce (π ($a ∨ $b)) (TYPE__Or $A $B) $h
  ↪ ∨ₑ [$a] [$b] [↑ (prop (s 0ₙ z)) (Or $A $B)] $h
      (λ x : π $a, inl $A $B (coerce (π $a) (El (prop (s 0ₙ z)) $A) x))
      (λ y : π $b, inr $A $B (coerce (π $b) (El (prop (s 0ₙ z)) $B) y));

// Ex and ∃. The body of the quantifier is converted under the binder.
coerce_rule coerce (TYPE__Ex $a $P)
                   (π (@∃ (⇑ ({|set|} (s 0ₙ z)) $a) (λ x, $F.[x]))) $h
  ↪ exElim $a $P
      (↓ (@∃ (⇑ ({|set|} (s 0ₙ z)) $a)
             (λ x : τ (⇑ ({|set|} (s 0ₙ z)) $a), $F.[x])))
      $h
      (λ (x : El ({|set|} (s 0ₙ z)) $a) (p : El (prop (s 0ₙ z)) ($P x)),
         ∃ᵢ [⇑ ({|set|} (s 0ₙ z)) $a]
            [λ x : τ (⇑ ({|set|} (s 0ₙ z)) $a), $F.[x]] x
            (coerce (El (prop (s 0ₙ z)) ($P x)) (π $F.[x]) p));
coerce_rule coerce (π (@∃ (⇑ ({|set|} (s 0ₙ z)) $a) (λ x, $F.[x])))
                   (TYPE__Ex $a $P) $h
  ↪ ∃ₑ [⇑ ({|set|} (s 0ₙ z)) $a]
       [λ x : τ (⇑ ({|set|} (s 0ₙ z)) $a), $F.[x]] $h
       [↑ (prop (s 0ₙ z)) (Ex $a $P)]
      (λ (x : τ (⇑ ({|set|} (s 0ₙ z)) $a)) (p : π $F.[x]),
         intro $a $P x (coerce (π $F.[x]) (El (prop (s 0ₙ z)) ($P x)) p));

// 3. The names for the tactic, to add when lambdapi registers them:
//      builtin "why3_read" ≔ read;
//      builtin "why3_atom" ≔ ↑;
