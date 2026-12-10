// The builtins of the why3 tactic for logic.agda: each one is a symbol of
// the encoding, or a definition from them. Lambdapi checks the type of a
// builtin modulo conversion, so these declarations are also the proof that
// the encoding has the shape the tactic expects.
require open AgdaTheory.noEta.Base AgdaTheory.Levels agda.logic;

// Universes: Agda's Prop and Set, at level 0.
symbol Prop' : TYPE ≔ U (prop (s 0ₙ z));
symbol Prf' : Prop' → TYPE ≔ El (prop (s 0ₙ z));
symbol Set' : TYPE ≔ U ({|set|} (s 0ₙ z));
symbol El' : Set' → TYPE ≔ El ({|set|} (s 0ₙ z));
builtin "Prop" ≔ Prop'; builtin "Prf" ≔ Prf';
builtin "Set" ≔ Set'; builtin "El" ≔ El';

// Connectives that are products of the encoding.
symbol imp : Prop' → Prop' → Prop' ≔
  λ A B, ⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) A (λ _, B);
symbol all : Π a : Set', (El' a → Prop') → Prop' ≔
  ⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z));
builtin "imp" ≔ imp; builtin "all" ≔ all;

// Connectives that are data types of logic.agda, or defined from them.
symbol eqv : Prop' → Prop' → Prop' ≔ λ A B, And (imp A B) (imp B A);
builtin "bot" ≔ False; builtin "top" ≔ True; builtin "not" ≔ Not;
builtin "and" ≔ And; builtin "or" ≔ Or; builtin "eqv" ≔ eqv;
builtin "ex" ≔ Ex;
