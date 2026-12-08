// Signature of the debug library (see ../README.md): two sorts, with
// constants, functions and predicates. The problems of the library are
// about these symbols, which are global symbols of another module, as in
// a development that uses a library.
require open Stdlib.Set Stdlib.Prop Stdlib.FOL;

constant symbol ind : Set;
constant symbol obj : Set;

constant symbol a : τ ind;
constant symbol b : τ ind;
constant symbol c : τ ind;
constant symbol d : τ ind;
constant symbol k : τ obj;

constant symbol f : τ ind → τ ind;
constant symbol g : τ ind → τ ind → τ ind;
constant symbol h : τ ind → τ obj;

// Predicates on ind.
symbol F : τ ind → Prop;
symbol G : τ ind → Prop;
symbol H : τ ind → Prop;
symbol I : τ ind → Prop;
symbol J : τ ind → Prop;
symbol K : τ ind → Prop;
symbol P : τ ind → Prop;
symbol Q : τ ind → Prop;
symbol S : τ ind → Prop;
symbol U : τ ind → Prop;

// A predicate on obj.
symbol T : τ obj → Prop;

// Relations on ind.
symbol E : τ ind → τ ind → Prop;
symbol L : τ ind → τ ind → Prop;
symbol F2 : τ ind → τ ind → Prop;
symbol G2 : τ ind → τ ind → Prop;
symbol H2 : τ ind → τ ind → Prop;
symbol J2 : τ ind → τ ind → Prop;
symbol P2 : τ ind → τ ind → Prop;
symbol Q2 : τ ind → τ ind → Prop;
symbol R2 : τ ind → τ ind → Prop;
