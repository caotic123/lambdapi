// Slow: CVC5 proves it and Carcara translates its proof, but the tactic
// takes more than a minute to check the translation (2026-12-08):
// not over after 150 s with CVC5 1.4.2, not over after 900 s with
// CVC5 1.3.4-dev.
// Not run by default: see "Time" in ../../README.md.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;
require open tests.reconstruction.debug.sig;
require alethe.core alethe.prop alethe.rare.prop alethe.quant;

prover "CVC5";
prover_timeout 10;

opaque symbol pel34 :
  π (((`∃ x, `∀ y, P x ⇔ P y) ⇔ ((`∃ x, Q x) ⇔ (`∀ y, Q y)))
     ⇔ ((`∃ x, `∀ y, Q x ⇔ Q y) ⇔ ((`∃ x, P x) ⇔ (`∀ y, P y)))) ≔
begin why3 end;
