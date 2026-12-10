// Translation of logic.agda, without its postulated statements (they are
// the goals of goals.lp). Written by hand after the printer of Agda2Dedukti
// (src/DkSyntax.hs, options --dk --lp), not by the tool: one "constant
// symbol" per postulate and constructor, and for a data type D the type
// TYPE__D, the code D and the rule that decodes it. "set" is written
// {|set|}, as in AgdaTheory/noEta/Base.lp.
// One difference with the translator: the types TYPE__False, TYPE__True,
// TYPE__And, TYPE__Or and TYPE__Ex are not declared "constant", so that
// stdlib_agda_map.lp can give them a rewriting rule. Lambdapi refuses a rule
// on a constant symbol.
require open AgdaTheory.noEta.Base;
require open AgdaTheory.Levels;

symbol TYPE__False : TYPE;
constant symbol False : El ({|set|} (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z)));
rule El _ False ↪ TYPE__False;

symbol TYPE__True : TYPE;
constant symbol True : El ({|set|} (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z)));
rule El _ True ↪ TYPE__True;
constant symbol tt : El (prop (s 0ₙ z)) True;

symbol TYPE__And : Π (A : El ({|set|} (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z)))), Π (B : El ({|set|} (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z)))), TYPE;
constant symbol And : El ({|set|} (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) ({|set|} (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ A, ⇝ ({|set|} (s (sₙ 0ₙ) z)) ({|set|} (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ B, ⋄ (prop (s 0ₙ z)))));
rule El _ (And $A $B) ↪ TYPE__And $A $B;
constant symbol conj : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ A, ⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ B, ⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) A (λ _, ⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) B (λ _, And A B)))));

symbol TYPE__Or : Π (A : El ({|set|} (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z)))), Π (B : El ({|set|} (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z)))), TYPE;
constant symbol Or : El ({|set|} (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) ({|set|} (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ A, ⇝ ({|set|} (s (sₙ 0ₙ) z)) ({|set|} (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ B, ⋄ (prop (s 0ₙ z)))));
rule El _ (Or $A $B) ↪ TYPE__Or $A $B;
constant symbol inl : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ A, ⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ B, ⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) A (λ _, Or A B))));
constant symbol inr : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ A, ⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ B, ⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) B (λ _, Or A B))));

symbol Not : El ({|set|} (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) ({|set|} (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ _, ⋄ (prop (s 0ₙ z))));
rule Not $A ↪ ⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) $A (λ _, False);

symbol TYPE__Ex : Π (A : El ({|set|} (s (sₙ 0ₙ) z)) (⋄ ({|set|} (s 0ₙ z)))), Π (P : El ({|set|} (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s 0ₙ z)) ({|set|} (s (sₙ 0ₙ) z)) A (λ _, ⋄ (prop (s 0ₙ z))))), TYPE;
constant symbol Ex : El ({|set|} (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) ({|set|} (s (sₙ 0ₙ) z)) (⋄ ({|set|} (s 0ₙ z))) (λ A, ⇝ ({|set|} (s (sₙ 0ₙ) z)) ({|set|} (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s 0ₙ z)) ({|set|} (s (sₙ 0ₙ) z)) A (λ _, ⋄ (prop (s 0ₙ z)))) (λ P, ⋄ (prop (s 0ₙ z)))));
rule El _ (Ex $A $P) ↪ TYPE__Ex $A $P;
constant symbol intro : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ ({|set|} (s 0ₙ z))) (λ A, ⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) ({|set|} (s (sₙ 0ₙ) z)) A (λ _, ⋄ (prop (s 0ₙ z)))) (λ P, ⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) A (λ a, ⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (P a) (λ _, Ex A P)))));

symbol fst : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ A, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ B, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (And A B) (λ _, A))))));
rule fst _ _ (conj _ _ $a _) ↪ $a;
symbol snd : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ A, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ B, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (And A B) (λ _, B))))));
rule snd _ _ (conj _ _ _ $b) ↪ $b;

symbol orElim : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ A, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ (prop (s 0ₙ z))) (λ B, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ C, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (Or A B) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) A (λ _, C)) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) B (λ _, C)) (λ _, C))))))))))));
rule orElim _ _ _ (inl _ _ $a) $f _ ↪ $f $a;
rule orElim _ _ _ (inr _ _ $b) _ $g ↪ $g $b;

symbol falseElim : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ C, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) False (λ _, C))));

symbol exElim : El (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⋄ ({|set|} (s 0ₙ z))) (λ A, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s 0ₙ z)) ({|set|} (s (sₙ 0ₙ) z)) A (λ _, (⋄ (prop (s 0ₙ z))))) (λ P, (⇝ ({|set|} (s (sₙ 0ₙ) z)) (prop (s 0ₙ z)) (⋄ (prop (s 0ₙ z))) (λ C, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (Ex A P) (λ _, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) (prop (s 0ₙ z)) A (λ a, (⇝ (prop (s 0ₙ z)) (prop (s 0ₙ z)) (P a) (λ _, C)))) (λ _, C))))))))));
rule exElim _ _ _ (intro _ _ $a $p) $f ↪ $f $a $p;

constant symbol D : El ({|set|} (s (sₙ 0ₙ) z)) (⋄ ({|set|} (s 0ₙ z)));
constant symbol a : El ({|set|} (s 0ₙ z)) D;
constant symbol f : El ({|set|} (s 0ₙ z)) (⇝ ({|set|} (s 0ₙ z)) ({|set|} (s 0ₙ z)) D (λ _, D));
constant symbol P : El ({|set|} (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s 0ₙ z)) ({|set|} (s (sₙ 0ₙ) z)) D (λ _, ⋄ (prop (s 0ₙ z))));
constant symbol Q : El ({|set|} (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s 0ₙ z)) ({|set|} (s (sₙ 0ₙ) z)) D (λ _, ⋄ (prop (s 0ₙ z))));
constant symbol R : El ({|set|} (s (sₙ 0ₙ) z)) (⇝ ({|set|} (s 0ₙ z)) ({|set|} (s (sₙ 0ₙ) z)) D (λ _, ⇝ ({|set|} (s 0ₙ z)) ({|set|} (s (sₙ 0ₙ) z)) D (λ _, ⋄ (prop (s 0ₙ z)))));
