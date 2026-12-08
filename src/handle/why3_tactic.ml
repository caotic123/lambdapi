(** Implementation of the why3 tactic. *)

open Lplib
open Timed
open Common open Error
open Core open Term open Print
open Goal

(** Logging function for external prover calling with Why3. *)
let log = Logger.make 'y' "why3" "why3 tactic"
let log = log.pp

(** Builtin configuration for propositional logic. *)
type config =
  { symb_Prop: sym (** Type of propositions. *)
  ; symb_P   : sym (** Encoding of propositions. *)
  ; symb_Set : sym (** Type of sets. *)
  ; symb_T   : sym (** Encoding of types. *)
  ; symb_or  : sym (** Disjunction(∨) symbol. *)
  ; symb_and : sym (** Conjunction(∧) symbol. *)
  ; symb_imp : sym (** Implication(⇒) symbol. *)
  ; symb_eqv : sym (** Equivalence(⇔) symbol. *)
  ; symb_bot : sym (** Bot(⊥) symbol. *)
  ; symb_top : sym (** Top(⊤) symbol. *)
  ; symb_not : sym (** Not(¬) symbol. *)
  ; symb_ex  : sym (** Exists(∃) symbol. *)
  ; symb_all : sym (** Forall(∀) symbol. *) }


(** [get_config ss pos] build the configuration using [ss]. *)
let get_config : Sig_state.t -> Pos.popt -> config = fun ss pos ->
  let builtin = Builtin.get ss pos [] in
  { symb_Prop= builtin "Prop"
  ; symb_P   = builtin "Prf"
  ; symb_Set = builtin "Set"
  ; symb_T   = builtin "El"
  ; symb_or  = builtin "or"
  ; symb_and = builtin "and"
  ; symb_imp = builtin "imp"
  ; symb_eqv = builtin "eqv"
  ; symb_bot = builtin "bot"
  ; symb_top = builtin "top"
  ; symb_not = builtin "not"
  ; symb_ex  = builtin "ex"
  ; symb_all = builtin "all" }

(** [default_prover] contains the name of the current prover. Note that it can
    be changed by using the "set prover <string>" command. *)
let default_prover : string ref = ref "Alt-Ergo"

(** [timeout] is the current time limit (in seconds) for a Why3 prover to find
    a proof. It can be changed with "set prover <int>". *)
let timeout : int ref = ref 2

(** [smt_proofs] tells whether provers are asked for a proof (experimental,
    only CVC5 for now). It is set by "lambdapi check
    --experimental-smt-proofs". *)
let smt_proofs : bool ref = ref false

(** Options added to the CVC5 command when [!smt_proofs] holds: the ones of
    the cvc5 -> Carcara -> Lambdapi pipeline of A. Coltellacci's thesis
    (§12.2). Print the proof in the Alethe format, justify rewrites by RARE
    rules instead of "hole" steps, give the pivots of resolution steps,
    eliminate mixed Int/Real arithmetic, and print rationals and negative
    literals as single tokens (e.g. 1/4, -1.5). Turn off the statistics
    that the command of Why3 asks for ("--stats-internal"), so that the
    output is only the answer and the proof, which Carcara reads as it
    is. Instantiate quantifiers by enumeration ("--enum-inst") before
    answering "unknown": without it, CVC5 1.3.4 does not prove a problem
    in which no ground term triggers E-matching, e.g. ∃x∀y R x y ⊢
    ∀y∃x R x y. Look for finite models as well ("--finite-model-find"):
    enumeration alone does not end on ∀y∃x E (f x) y, ∀y∃x E (g x) y ⊢
    ∀z∃x E (f (g x)) z with E transitive and a congruence for f. *)
let cvc5_proof_options =
  "--dump-proofs --proof-format-mode=alethe --proof-granularity=dsl-rewrite \
   --proof-alethe-res-pivots --proof-elim-subtypes --print-arith-lit-token \
   --no-stats --no-stats-internal --enum-inst --finite-model-find"

(** [why3_config] is the Why3 configuration read from the configuration file
   (["~/.why3.conf"] usually). For more information, visit the Why3
   documentation at http://why3.lri.fr/api/Whyconf.html. *)
let why3_config : Why3.Whyconf.config =
  let cfg = Why3.Whyconf.init_config None in
  let provers = Why3.Whyconf.get_provers cfg in
  Console.out 2 "provers available for why3:";
  let prover p _ = Console.out 2 "%a" Why3.Whyconf.print_prover p in
  Why3.Whyconf.Mprover.iter prover provers;
  cfg

(** [why3_main] is the main section of the Why3 configuration. *)
let why3_main : Why3.Whyconf.main = Why3.Whyconf.get_main why3_config

(** [why3_env] is the initialized Why3 environment. *)
let why3_env : Why3.Env.env =
  Why3.Env.create_env (Why3.Whyconf.loadpath why3_main)

(** Data type used to record how Lambdapi symbols, variables and terms are
    mapped to Why3 symbols or variables. *)
type l2y =
  { s2ts : (sym * Why3.Ty.tysymbol) list
  (* Mapping of type symbols. *)
  ; t2ts : (term * Why3.Ty.tysymbol) list
  (* Mapping of non-Why3 subtypes. *)
  ; v2ts : (var * Why3.Ty.tysymbol) list
  (* Mapping of sort variables, which are abstract types. *)
  ; s2ls : (sym * (Why3.Term.lsymbol * bool)) list
  (* Mapping of function symbols. [true] is for predicates. *)
  ; v2ls : (var * (Why3.Term.lsymbol * bool)) list
  (* Mapping of environment variables. [true] is for predicates. *)
  ; t2ls : (term * Why3.Term.lsymbol) list
  (* Mapping of non-Why3 subterms. *)
  ; v2vs : (var * Why3.Term.vsymbol) list
  (* Mapping of object variables. *)
  }

(** Result of a prover call. *)
type output_solver =
  | Proof of
      { problem : string; output : string
      ; l2y : l2y; hyps : (string * Why3.Term.term) list }
  (** Valid, with a proof: [problem] is the SMT-LIB problem sent to the
      prover, and [output] is what the prover printed ("unsat" and an
      Alethe proof for CVC5). [l2y] maps the symbols and variables of the
      goal to Why3, and [hyps] are the translated hypotheses, with their
      names, in the order of the task. *)
  | Invalid of string (** No proof found, by the prover of that name. *)
  | Holey (** Valid, but no proof was asked for. *)

let empty_l2y =
  {s2ts=[]; v2ts=[]; t2ts=[]; s2ls=[]; v2ls=[]; v2vs=[]; t2ls=[]}

let l2y ppf m =
  let open Debug.D in
  Base.out ppf
    "{s2ts=%a; v2ts=%a; t2ts=%a; s2ls=%a; v2ls=%a; v2vs=%a; t2ls=%a}"
    (list (pair sym Why3.Pretty.print_ts)) m.s2ts
    (list (pair var Why3.Pretty.print_ts)) m.v2ts
    (list (pair term Why3.Pretty.print_ts)) m.t2ts
    (list (pair sym (pair Why3.Pretty.print_ls bool))) m.s2ls
    (list (pair var (pair Why3.Pretty.print_ls bool))) m.v2ls
    (list (pair var Why3.Pretty.print_vs)) m.v2vs
    (list (pair term Why3.Pretty.print_ls)) m.t2ls

(** [fresh_id name] is a Why3 identifier for the Lambdapi symbol or variable
    [name], with a name that the printer of the driver keeps as it is, so
    that the names of the SMT-LIB problem, hence of the proof, are the ones
    of the map [l2y]. The printer renames an identifier that SMT-LIB cannot
    write ([ev'] becomes [evqt], [Ψ] becomes [zzzz]), that is a name of
    SMT-LIB or of a prover ([not], [true], [map], [member]: the list is
    private to Why3), or that another identifier already has. So the name
    is made of the letters and digits of [name], then ["_"] and a number
    that no other identifier of the task has ([ev_3]). Such a name is not
    one of Alethe ([cl]) or of Carcara's translation either ([a0], [t1],
    [hGoal]). [reset_ids ()] starts the numbers of a new task. *)
let fresh_id, reset_ids =
  let n = Stdlib.ref 0 in
  let fresh_id name =
    let letter = function 'a'..'z' | 'A'..'Z' -> true | _ -> false in
    let keep c = if letter c || ('0' <= c && c <= '9') then c else '_' in
    let parts = String.split_on_char '_' (String.map keep name) in
    let base = String.concat "_" (List.filter (fun p -> p <> "") parts) in
    let base = if base <> "" && letter base.[0] then base else "x" ^ base in
    let i = Stdlib.(!n) in
    Stdlib.incr n;
    Why3.Ident.id_fresh (Printf.sprintf "%s_%d" base i)
  in
  fresh_id, fun () -> Stdlib.(n := 0)

(** Translation functions below raise Exit if a term cannot be
    translated. They return an update l2y map as well because mappings are
    done while translating terms. *)

(** [translate_set m t] tries to translate a Lambdapi term [t:Set] to a Why3
    type. *)
let rec translate_set m t =
  if Logger.log_enabled() then log "translate_set %a [%a]" l2y m term t;
  match get_args t with
  | Symb s, ts ->
      let m, ts = translate_sets m ts in
      let m, s =
        match List.assoc_opt s m.s2ts with
        | Some s' -> m, s'
        | None ->
            let id = fresh_id s.sym_name in
            let s' = Why3.Ty.create_tysymbol id [] Why3.Ty.NoDef in
            if Logger.log_enabled() then
              log "add tysymbol %a" Why3.Pretty.print_ts s';
            {m with s2ts=(s,s')::m.s2ts}, s'
      in
      m, Why3.Ty.ty_app s ts
  | Vari x, [] ->
      begin
        match List.assoc_eq_opt eq_vars x m.v2ts with
        | Some ts -> m, Why3.Ty.ty_app ts []
        | None -> raise Exit
      end
  | _ -> raise Exit
      (*try m, Why3.Ty.ty_app (List.assoc_eq (Eval.eq_modulo []) t m.t2ts) []
      with Not_found ->
        let id = Why3.Ident.id_fresh "T" in
        let s = Why3.Ty.create_tysymbol id [] Why3.Ty.NoDef in
        {m with t2ts = (t,s)::m.t2ts}, Why3.Ty.ty_app s []*)

and translate_sets m ts =
  List.fold_right
    (fun t (m,ts) -> let m,t = translate_set m t in m, t::ts)
    ts (m,[])

(** [translate_type m t] tries to translate a Lambdapi term [t:TYPE] of the
    form [P _] to a Why3 type. *)
let translate_type cfg m t =
  if Logger.log_enabled() then log "translate_type %a [%a]" l2y m term t;
  match get_args t with
  | Symb s, [t] when s == cfg.symb_T -> translate_set m t
  | _ -> raise Exit

(*let translate_types cfg m ts =
  List.fold_right
    (fun t (m,ts) -> let m,t = translate_type cfg m t in m, t::ts)
    ts (m,[])*)

(** [translate_pred_type cfg m t] tries to translate a Lambdapi term [t] of
    the form [T a1 → .. → T an → Prop] to a Why3 type. *)
let translate_pred_type cfg =
  let rec aux acc m t =
    if Logger.log_enabled() then
      log "translate_pred_type %a [%a]" l2y m term t;
    match unfold t with
    | Symb s -> if s == cfg.symb_Prop then m, List.rev acc else raise Exit
    | Prod(a,b) ->
        let m,a = translate_type cfg m a in
        let _,b = unbind b in
        aux (a::acc) m b
    | _ -> raise Exit
  in aux []

(** [translate_fun_type cfg m t] tries to translate a Lambdapi term [t] of the
    form [T a1 → .. → T an → T a] to a Why3 type. *)
let translate_fun_type cfg =
  let rec aux acc m t =
    if Logger.log_enabled() then
      log "translate_fun_type %a [%a]" l2y m term t;
    match unfold t with
    | Prod(a,b) ->
        let m,a = translate_type cfg m a in
        let _,b = unbind b in
        aux (a::acc) m b
    | _ ->
        let m,a = translate_type cfg m t in
        m, List.rev acc, a
  in aux []

(** [unfolds s t] is the weak head normal form of [t], whose head symbol is
    [s], if [s] has a definition or rewriting rules and the head symbol of
    this normal form is not [s]. *)
let unfolds : sym -> term -> term option = fun s t ->
  if !(s.sym_def) = None && !(s.sym_rules) = [] then None
  else
    let t' = Eval.whnf [] t in
    match get_args t' with
    | Symb s', _ when s' == s -> None
    | _ -> Some t'

(** [translate_term cfg m t] tries to translate a Lambdapi term [t:T _] to a
    Why3 term. *)
let rec translate_term cfg m t =
  if Logger.log_enabled() then log "translate_term %a [%a]" l2y m term t;
  match get_args t with
  | Symb s, ts ->
      begin
        match unfolds s t with
        | Some t -> translate_term cfg m t
        | None ->
        match List.assoc_eq_opt (==) s m.s2ls with
        | Some(_, true) -> assert false
        | Some(s, false) ->
            let m, ts = translate_terms cfg m ts in
            m, Why3.Term.t_app_infer s ts
        | None ->
            let m, tys, a = translate_fun_type cfg m !(s.sym_type) in
            let id = fresh_id s.sym_name in
            let f = Why3.Term.create_fsymbol id tys a in
            if Logger.log_enabled() then
              log "add psymbol %a : %a → %a" Why3.Pretty.print_ls f
                (Debug.D.list Why3.Pretty.print_ty) tys
                Why3.Pretty.print_ty a;
            let m = {m with s2ls = (s,(f,false))::m.s2ls} in
            let m, ts = translate_terms cfg m ts in
            m, Why3.Term.t_app_infer f ts
      end
  | Vari x, ts ->
      begin
        match List.assoc_eq_opt eq_vars x m.v2vs with
        | Some v ->
            if ts = [] then m, Why3.Term.t_var v else raise Exit
        | None ->
            match List.assoc_eq_opt eq_vars x m.v2ls with
            | Some(_, true) -> assert false
            | Some(s, false) ->
                let m, ts = translate_terms cfg m ts in
                m, Why3.Term.t_app_infer s ts
            | None -> raise Exit (* variable that the task does not have *)
      end
  | _ -> raise Exit

and translate_terms cfg m ts =
  List.fold_right
    (fun t (m,ts) -> let m,t = translate_term cfg m t in m, t::ts)
    ts (m,[])

(** [translate_prop cfg m t] tries to translation a Lambdapi term [t:Prop] to
    a Why3 proposition. *)
let rec translate_prop : config -> l2y -> term -> l2y * Why3.Term.term =
  let default m t =
    try
      let sym = List.assoc_eq (Eval.eq_modulo []) t m.t2ls in
      m, Why3.Term.ps_app sym []
    with Not_found ->
      let sym = Why3.Term.create_psymbol (fresh_id "X") [] in
      if Logger.log_enabled() then
        log "abstract [%a] as psymbol %a" term t Why3.Pretty.print_ls sym;
      {m with t2ls = (t,sym)::m.t2ls}, Why3.Term.ps_app sym []
  in
  fun cfg m t ->
  if Logger.log_enabled() then log "translate_prop %a [%a]" l2y m term t;
  match get_args t with
  | Symb s, [t1;t2] when s == cfg.symb_and ->
      let m, t1 = translate_prop cfg m t1 in
      let m, t2 = translate_prop cfg m t2 in
      m, Why3.Term.t_and t1 t2
  | Symb s, [t1;t2] when s == cfg.symb_or ->
      let m, t1 = translate_prop cfg m t1 in
      let m, t2 = translate_prop cfg m t2 in
      m, Why3.Term.t_or t1 t2
  | Symb s, [t1;t2] when s == cfg.symb_imp ->
      let m, t1 = translate_prop cfg m t1 in
      let m, t2 = translate_prop cfg m t2 in
      m, Why3.Term.t_implies t1 t2
  | Symb s, [t1;t2] when s == cfg.symb_eqv ->
      let m, t1 = translate_prop cfg m t1 in
      let m, t2 = translate_prop cfg m t2 in
      m, Why3.Term.t_iff t1 t2
  | Symb s, [t] when s == cfg.symb_not ->
      let m, t = translate_prop cfg m t in
      m, Why3.Term.t_not t
  | Symb s, [] when s == cfg.symb_bot ->
      m, Why3.Term.t_false
  | Symb s, [] when s == cfg.symb_top ->
      m, Why3.Term.t_true
  | Symb s, [a;Abst(_,t)] when s == cfg.symb_ex ->
      let m,a = translate_set m a
      and x,t = unbind t in
      let id = fresh_id (base_name x) in
      let v = Why3.Term.create_vsymbol id a in
      if Logger.log_enabled() then
        log "add vsymbol %a" Why3.Pretty.print_vs v;
      let m = {m with v2vs = (x,v)::m.v2vs} in
      let m,t = translate_prop cfg m t in
      (* remove x from m.v2vs ? *)
      m, Why3.Term.t_exists_close [v] [] t
  | Symb s, [a;Abst(_,t)] when s == cfg.symb_all ->
      let m,a = translate_set m a
      and x,t = unbind t in
      let id = fresh_id (base_name x) in
      let v = Why3.Term.create_vsymbol id a in
      if Logger.log_enabled() then
        log "add vsymbol %a" Why3.Pretty.print_vs v;
      let m = {m with v2vs = (x,v)::m.v2vs} in
      let m,t = translate_prop cfg m t in
      (* remove x from m.v2vs ? *)
      m, Why3.Term.t_forall_close [v] [] t
  | Vari x, ts ->
      begin
        match List.assoc_eq_opt eq_vars x m.v2ls with
        | Some(_, false) -> assert false
        | Some(s, true) ->
            begin
              try
                let m, ts = translate_terms cfg m ts in
                m, Why3.Term.ps_app s ts
              with Exit -> default m t
            end
        | None -> default m t
      end
  | Symb s, ts ->
      begin
        match unfolds s t with
        | Some t -> translate_prop cfg m t
        | None ->
        match List.assoc_eq_opt (==) s m.s2ls with
        | Some(_, false) -> assert false
        | Some(s, true) ->
            begin
              try
                let m, ts = translate_terms cfg m ts in
                m, Why3.Term.ps_app s ts
              with Exit -> default m t
            end
        | None ->
            begin
              try
                let m, tys = translate_pred_type cfg m !(s.sym_type) in
                let id = fresh_id s.sym_name in
                let f = Why3.Term.create_psymbol id tys in
                if Logger.log_enabled() then
                  log "add psymbol %a : %a" Why3.Pretty.print_ls f
                    (Debug.D.list Why3.Pretty.print_ty) tys;
                let m = {m with s2ls = (s,(f,true))::m.s2ls} in
                let m, ts = translate_terms cfg m ts in
                m, Why3.Term.ps_app f ts
              with Exit -> default m t
            end
      end
  | _ -> default m t

(** [translate_hyp cfg m a] tries to translate the type [a] of a hypothesis
    to a Why3 proposition: [P t] is [t], [P t → b] is an implication and
    [Π x : T s, b] is a universal quantification. With the rules of the
    Stdlib, these products are the normal forms of [P (t ⇒ _)] and
    [P (∀ _)]. *)
let rec translate_hyp : config -> l2y -> term -> l2y * Why3.Term.term =
  fun cfg m a ->
  match unfold a with
  | Prod(d,b) ->
      begin
        match get_args d with
        | Symb s, [t] when s == cfg.symb_P && not (binder_occur b) ->
            let m, t = translate_prop cfg m t in
            let _, b = unbind b in
            let m, b = translate_hyp cfg m b in
            m, Why3.Term.t_implies t b
        | Symb s, [t] when s == cfg.symb_T ->
            let m, t = translate_set m t
            and x, b = unbind b in
            let v = Why3.Term.create_vsymbol (fresh_id (base_name x)) t in
            let m = {m with v2vs = (x,v)::m.v2vs} in
            let m, b = translate_hyp cfg m b in
            m, Why3.Term.t_forall_close [v] [] b
        | _ -> raise Exit
      end
  | _ ->
      match get_args a with
      | Symb s, [t] when s == cfg.symb_P -> translate_prop cfg m t
      | _ -> raise Exit

(** [translate_goal ss pos env g] translates the hypotheses [env] and the goal
    [g] into a Why3 task. It also returns the map of the translation and the
    translated hypotheses, with their names. *)
let translate_goal :
      Sig_state.t -> Pos.popt -> Env.env -> term
      -> Why3.Task.task * l2y * (string * Why3.Term.term) list =
  fun ss pos env g ->
  let cfg = get_config ss pos in
  reset_ids ();
  (* Translate environment. *)
  let translate_env_elt (name,(x,a,_)) (m,hyps) =
    (*if Logger.log_enabled() then log "translate_env_elt %a %a %s : %a"
      l2y m Debug.D.(list (pair string Why3.Pretty.print_term)) hyps
      name term a;*)
    match get_args a with
    | Symb s, [] when s == cfg.symb_Set ->
        (* A sort variable is a fixed but arbitrary sort: it is declared as
           an abstract type, not as a type variable, which the SMT-LIB
           printer does not accept ("polymorphism must be encoded"). *)
        let ts = Why3.Ty.create_tysymbol (fresh_id name) [] Why3.Ty.NoDef in
        if Logger.log_enabled() then
          log "add tysymbol %a" Why3.Pretty.print_ts ts;
        {m with v2ts = (x,ts)::m.v2ts}, hyps
    | Symb s, [t] when s == cfg.symb_T -> (* object *)
        let m,t = translate_set m t in
        let id = fresh_id name in
        let f = Why3.Term.create_fsymbol id [] t in
        if Logger.log_enabled() then
          log "add fsymbol %a" Why3.Pretty.print_ls f;
        {m with v2ls = (x,(f,false))::m.v2ls}, hyps
    | Symb s, [t] when s == cfg.symb_P -> (* assumption *)
        let m,t = translate_prop cfg m t in
        m, (name,t)::hyps
    | _ ->
        try (* predicate symbol *)
          let m, tys = translate_pred_type cfg m a in
          let id = fresh_id name in
          let f = Why3.Term.create_psymbol id tys in
          if Logger.log_enabled() then
            log "add psymbol %a" Why3.Pretty.print_ls f;
          {m with v2ls = (x,(f,true))::m.v2ls}, hyps
        with Exit ->
        try (* function symbol *)
          let m, tys, b = translate_fun_type cfg m a in
          let id = fresh_id name in
          let f = Why3.Term.create_fsymbol id tys b in
          if Logger.log_enabled() then
            log "add fsymbol %a" Why3.Pretty.print_ls f;
          {m with v2ls = (x,(f,false))::m.v2ls}, hyps
        with Exit -> (* assumption whose type is a product *)
          let m,t = translate_hyp cfg m a in
          m, (name,t)::hyps
  in
  let translate_env_elt b m = try translate_env_elt b m with Exit -> m in
  let m, hyps = List.fold_right translate_env_elt env (empty_l2y, []) in
  if Logger.log_enabled() then log "hyps: %a"
    Debug.D.(list (pair string Why3.Pretty.print_term)) hyps;
  (* Translate the goal. *)
  let m, g =
    match get_args g with
    | Symb s, [t] when s == cfg.symb_P ->
        begin
          try translate_prop cfg m t
          with Exit -> fatal pos "The goal cannot be translated to Why3."
        end
    | _ -> fatal pos "The goal is not of the form [%a _]." sym cfg.symb_P
  in
  if Logger.log_enabled() then log "goal: %a" Why3.Pretty.print_term g;
  if Logger.log_enabled() then log "map: %a" l2y m;
  (* Build the task. *)
  let tsk = None in
  (* Add the declarations of type symbols. *)
  let add_s2ts_decl tsk (_,tsym) = Why3.Task.add_ty_decl tsk tsym in
  let tsk = List.fold_left add_s2ts_decl tsk m.s2ts in
  let add_t2ts_decl tsk (_,tsym) = Why3.Task.add_ty_decl tsk tsym in
  let tsk = List.fold_left add_t2ts_decl tsk m.t2ts in
  let add_v2ts_decl tsk (_,tsym) = Why3.Task.add_ty_decl tsk tsym in
  let tsk = List.fold_left add_v2ts_decl tsk m.v2ts in
  if Logger.log_enabled() then log "%a" Why3.Pretty.print_task tsk;
  (* Add the declarations of term symbols. *)
  let add_s2ls_decl tsk (_,(lsym,_)) = Why3.Task.add_param_decl tsk lsym in
  let tsk = List.fold_left add_s2ls_decl tsk m.s2ls in
  let add_v2ls_decl tsk (_,(lsym,_)) = Why3.Task.add_param_decl tsk lsym in
  let tsk = List.fold_left add_v2ls_decl tsk m.v2ls in
  let add_t2ls_decl tsk (_,lsym) = Why3.Task.add_param_decl tsk lsym in
  let tsk = List.fold_left add_t2ls_decl tsk m.t2ls in
  (* Add the declarations of assumptions. *)
  let add_hyp_decl tsk (name,prop) =
    let axiom = Why3.Decl.create_prsymbol (Why3.Ident.id_fresh name) in
    Why3.Task.add_prop_decl tsk Why3.Decl.Paxiom axiom prop
  in
  let tsk = List.fold_left add_hyp_decl tsk hyps in
  (* Add the goal. *)
  let goal = Why3.Decl.create_prsymbol (Why3.Ident.id_fresh "G") in
  let tsk = Why3.Task.add_prop_decl tsk Why3.Decl.Pgoal goal g in
  if Logger.log_enabled() then log "%a" Why3.Pretty.print_task tsk;
  tsk, m, hyps

(** [run tsk pos prover_name] sends [tsk] to [prover_name]. If [!smt_proofs]
    holds and the prover is CVC5, the prover is also asked for a proof. *)
let run :
  Why3.Task.task -> l2y -> (string * Why3.Term.term) list -> Pos.popt
  -> string -> output_solver =
  fun tsk l2y hyps pos prover_name ->
  (* Filter the set of why3 provers. *)
  let filter = Why3.Whyconf.parse_filter_prover prover_name in
  let provers = Why3.Whyconf.filter_provers why3_config filter in
  (* Fail if we did not find a matching prover. *)
  if Why3.Whyconf.Mprover.is_empty provers then
    begin
      fatal_msg "Your prover might not be installed or detected.\n";
      fatal_msg "Remember to run \"why3 config detect\" \
                 after installing a prover.";
      fatal_msg "Why3 configuration read from \"%s\".\n"
        (Why3.Whyconf.get_conf_file why3_config);
      let provers = Why3.Whyconf.get_provers why3_config in
      if Why3.Whyconf.Mprover.is_empty provers then
        fatal_msg "There are no available provers.@."
      else
        begin
          fatal_msg "The available provers are:@.";
          let f p _ = fatal_msg " - %a@." Why3.Whyconf.print_prover p in
          Why3.Whyconf.Mprover.iter f provers
        end;
      fatal pos "prover \"%s\" not found.@." prover_name;
    end;
  (* Return the prover configuration and load the driver. *)
  let prover = snd (Why3.Whyconf.Mprover.max_binding provers) in
  let driver =
    try Why3.Driver.load_driver_for_prover why3_main why3_env prover
    with e -> fatal pos "Failed to load driver for \"%s\": %a"
                prover.prover.prover_name Why3.Exn_printer.exn_printer e
  in
  (* Ask for a proof if required and supported. *)
  let with_proof =
    !smt_proofs && String.lowercase_ascii prover.prover.prover_name = "cvc5"
  in
  (* Actually run the prover. *)
  let command = prover.Why3.Whyconf.command in
  let command =
    if with_proof then command ^ " " ^ cvc5_proof_options else command
  and limits = {Why3.Call_provers.empty_limits
              with limit_time = float_of_int !timeout} in
  let call =
    Why3.Driver.prove_task ~command ~config:why3_main ~limits driver tsk in
  let res = Why3.Call_provers.wait_on_call call in
  if res.pr_answer <> Why3.Call_provers.Valid then
    Invalid prover.prover.prover_name
  else if not with_proof then Holey
  else
    (* The problem as the driver printed it for the prover: a proof checker
       needs it next to the proof. *)
    let problem = Format.asprintf "%a" (Why3.Driver.print_task driver) tsk in
    Proof {problem; output = res.pr_output; l2y; hyps}

(** [handle ss pos prover_name gt] runs the Why3 prover corresponding to
    [prover_name] (if given or a default one otherwise) on the goal type
    [gt]. *)
let handle :
  Sig_state.t -> Pos.popt -> string option -> goal_typ -> output_solver =
  fun ss pos prover_name
      ({goal_meta = _; goal_hyps = hyps; goal_type = t} as gt) ->
  let g = Typ gt in
  if Logger.log_enabled() then log "%a" Goal.pp g;
  (* Encode the goal in Why3. *)
  let tsk, l2y, why3_hyps = translate_goal ss pos hyps t in
  (* Get the name of the prover. *)
  let prover_name = Option.get !default_prover prover_name in
  if Logger.log_enabled() then log "running with prover \"%s\"" prover_name;
  (* Run the task with the prover named [prover_name]. *)
  run tsk l2y why3_hyps pos prover_name
