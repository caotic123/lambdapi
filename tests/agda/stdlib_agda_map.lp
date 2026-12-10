// Map from the logic of logic.agda, in the encoding of Agda2Dedukti, to the
// logic of the Stdlib, at level 0: Set and Prop of Agda are
// U ({|set|} (s 0ₙ z)) and U (prop (s 0ₙ z)).
//
// It is made of two functions and of rewriting rules only: no builtin, no
// proof. With it, an Agda statement A and its reading in the Stdlib are
// convertible:
//
//     El (prop (s 0ₙ z)) A  ≡  π (↑ (prop (s 0ₙ z)) A)
//
// and ↑ (prop (s 0ₙ z)) A computes to a formula written with the connectives
// of the Stdlib (the builtins of the why3 tactic).
//
// No rule is added about a connective of the Stdlib: π (a ∧ b) and the other
// types of the Stdlib reduce as before, so a proof written for the Stdlib,
// like the ones Carcara produces, checks as before. It is the types of Agda
// that reduce to types of the Stdlib.
//
// What is assumed. The rules about products (section 2) cannot be wrong
// without being noticed: both sides decode to the same product. The rules
// about data types (section 3) are assumptions: they say that the elements
// of a data type of Agda are the proofs of a connective of the Stdlib.
// stdlib_agda_map_test.lp proves the rules of the Stdlib for these
// connectives from the constructors and the functions of Agda, which fails
// if a rule of section 3 names the wrong connective.
//
// What logic.lp must allow. Section 3 gives a rule to TYPE__False,
// TYPE__True, TYPE__And, TYPE__Or and TYPE__Ex, so these symbols cannot be
// declared "constant", which is how Agda2Dedukti prints them.
//
// Critical pairs. The only term on which two rules of this file apply is
// π (↑ (prop (s 0ₙ z)) A) with A a connective: the rule of section 4 at the
// top, a rule of ↑ inside. That makes seven pairs. Lambdapi checks a pair
// when a rule is added, with two limits: it skips a rule whose left-hand
// side has a λ (the rule of ⇒ below), and it can miss a pair when the rule
// that applies inside is declared after the rule that applies at the top.
// Hence the rule of section 4 comes last. The seven pairs are also asserted
// joinable in stdlib_agda_map_test.lp.
//
// No rule has a wildcard for a sort: with one, a pair would be joinable only
// for its well-typed instances.
require open AgdaTheory.noEta.Base AgdaTheory.Levels agda.logic;
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;

// 1. Sets. ⇑ sees a set of Agda from the Stdlib.
//    ⇑ takes the sort first, like El, so that its rule has the shape that
//    the inversion of τ by lambdapi accepts (τ (⇑ s a) ↪ El s a).
symbol ⇑ : Π s : Sort, U s → Set;
rule τ (⇑ ({|set|} (s 0ₙ z)) $a) ↪ El ({|set|} (s 0ₙ z)) $a;

// Propositions. ↑ sees a proposition of Agda from the Stdlib. The rule that
// decodes it is in section 4.
symbol ↑ : Π s : Sort, U s → Prop;

// 2. Products. Both logics decode them to the product of lambdapi.
rule ↑ (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) $A (λ _, $B))
   ↪ ↑ (prop (s 0ₙ z)) $A ⇒ ↑ (prop (s 0ₙ z)) $B;

rule ↑ (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) $a $P)
   ↪ `∀ x : τ (⇑ ({|set|} (s 0ₙ z)) $a), ↑ (prop (s 0ₙ z)) ($P x);

// 3. Data types. Two rules per data type: ↑ sends it to a connective of the
//    Stdlib, and its elements are the proofs of that connective.
rule ↑ (prop (s 0ₙ z)) False ↪ ⊥;
rule TYPE__False ↪ π ⊥;

rule ↑ (prop (s 0ₙ z)) True ↪ ⊤;
rule TYPE__True ↪ π ⊤;

rule ↑ (prop (s 0ₙ z)) (And $A $B)
   ↪ ↑ (prop (s 0ₙ z)) $A ∧ ↑ (prop (s 0ₙ z)) $B;
rule TYPE__And $A $B
   ↪ π (↑ (prop (s 0ₙ z)) $A ∧ ↑ (prop (s 0ₙ z)) $B);

rule ↑ (prop (s 0ₙ z)) (Or $A $B)
   ↪ ↑ (prop (s 0ₙ z)) $A ∨ ↑ (prop (s 0ₙ z)) $B;
rule TYPE__Or $A $B
   ↪ π (↑ (prop (s 0ₙ z)) $A ∨ ↑ (prop (s 0ₙ z)) $B);

rule ↑ (prop (s 0ₙ z)) (Ex $a $P)
   ↪ `∃ x : τ (⇑ ({|set|} (s 0ₙ z)) $a), ↑ (prop (s 0ₙ z)) ($P x);
rule TYPE__Ex $a $P
   ↪ π (`∃ x : τ (⇑ ({|set|} (s 0ₙ z)) $a), ↑ (prop (s 0ₙ z)) ($P x));

// 4. π decodes ↑. This rule applies at the top of the rules of ↑ above, so
//    it comes last (see "Critical pairs").
rule π (↑ (prop (s 0ₙ z)) $A) ↪ El (prop (s 0ₙ z)) $A;
