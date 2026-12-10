// Port to today's syntax of test_files/tests/OK/nat.lp of
// https://github.com/Deducteam/dk2agda (commit 149051c, 2020-07-31), itself
// a copy of a test of lambdapi. Changes: ";" after each command, "set
// builtin" written "builtin", "definition" written "symbol". The infix
// notations "+" and "×" of add and mul are dropped (today a notation is
// given to the symbol under its own name), so their rules are written with
// add and mul. Today a number is read in base 10, with builtins for the ten
// digits, "+" and "*": the example forty_two ≔ 42 is left out and the 2 of
// double is written s (s z).
require open tests.dk2agda.bool;

// Data type of natural numbers.

constant symbol N : TYPE;

constant symbol z : N;
constant symbol s : N → N;

// Enabling built-in natural number literal.

builtin "0"  ≔ z;
builtin "+1" ≔ s;

// Addition function.

symbol add : N → N → N;

rule add z      $n     ↪ $n
with add (s $m) $n     ↪ s (add $m $n)
with add $m     z      ↪ $m
with add $m     (s $n) ↪ s (add $m $n);

// Multiplication function.

symbol mul : N → N → N;

rule mul z      _      ↪ z
with mul (s $m) $n     ↪ add $n (mul $m $n)
with mul _      z      ↪ z
with mul $m     (s $n) ↪ add $m (mul $m $n);

// Doubling function.

symbol double n ≔ mul n (s (s z));

// Equality function.

symbol eq_nat : N → N → B;

rule eq_nat z      z      ↪ true
with eq_nat (s $m) (s $n) ↪ eq_nat $m $n
with eq_nat z      (s _)  ↪ false
with eq_nat (s _)  z      ↪ false;

// Less than function.

symbol le_nat : N → N → B;

rule le_nat z      z      ↪ false
with le_nat z      (s _)  ↪ true
with le_nat (s $m) (s $n) ↪ le_nat $m $n;
