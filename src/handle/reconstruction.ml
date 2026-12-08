(** Proof reconstruction through Carcara (experimental).

    When the why3 tactic gets an Alethe proof from CVC5 (see
    "--experimental-smt-proofs"), the proof and the SMT-LIB problem that Why3
    sent to CVC5 are handed to the Lambdapi backend of Carcara ("carcara
    translate lambdapi", from the fork NotBad4U/carcara, branch
    lambdapi-refactor). The Lambdapi file it produces is parsed, its lemmas
    are lifted over the variables of the goal (see [Lift]) and checked in
    the current module (see [inject]), and a debugging report compares the
    last lemma with the goal (see [bridges]). The tactic still admits the
    goal. *)

open Lplib
open Extra
open Common
open Error
open Core
open Timed

(** Logging function for the reconstruction. *)
let log = Logger.make 'h' "carc" "Carcara reconstruction"
let log = log.pp

(** [command] is the command that runs Carcara. It is set by "--carcara". *)
let command : string Stdlib.ref = Stdlib.ref "carcara"

(** [options] are the options of every run of Carcara. "--no-sharing": every
    term is printed in full. Otherwise Carcara names each closed subterm
    with a definition [p_N], and its proofs unfold these names with
    "simplify p_N": once a definition is lifted (see [Lift]), its unfolding
    is an unreduced application, which the next tactic of the proof does not
    expect. *)
let options : string list =
  ["--expand-let-bindings"; "--allow-int-real-subtyping"; "--no-sharing"]

(** [handle ss cmd] handles the command [cmd] in the state [ss], as in a
    file. It is [Command.handle], which this module cannot depend on: it is
    set by [Compile]. *)
let handle : (Sig_state.t -> Parsing.Syntax.p_command -> Sig_state.t)
    Stdlib.ref =
  Stdlib.ref (fun _ _ -> assert false)

(** [tactics ss ps prf] runs the proof script [prf] in the proof state [ps]
    and returns the final proof state. It is built on [Tactic.handle],
    which this module cannot depend on either: it is set by [Compile]. *)
let tactics :
  (Sig_state.t -> Proof.proof_state -> Parsing.Syntax.p_proof
   -> Proof.proof_state) Stdlib.ref =
  Stdlib.ref (fun _ _ _ -> assert false)

(** The goal of a why3 call, after the introductions of the tactic. *)
type goal =
  { hyps : Env.env
  ; target : Term.term
  ; l2y : Why3_tactic.l2y
  ; why3_hyps : (string * Why3.Term.term) list
  (** In the order of the task: the N-th one is the Alethe assumption
      [aN]. *) }

(** [premise i] is the name of the [i]-th assumption of an Alethe proof,
    which stands for the [i]-th hypothesis sent to the prover. *)
let premise : int -> string = fun i -> "a" ^ string_of_int i

(** [names goal] maps the names that Carcara's translation declares to the
    terms of [goal] they stand for: the Why3 names of the symbols and
    variables of the goal (Carcara keeps the SMT-LIB names, which are the
    Why3 ones), and [premise i] for the [i]-th hypothesis sent to the
    prover. *)
let names : goal -> Term.term StrMap.t = fun goal ->
  let ts_name ts = ts.Why3.Ty.ts_name.id_string in
  let ls_name ls = ls.Why3.Term.ls_name.id_string in
  let hyp i (name, _) = premise i, Term.mk_Vari (Env.find name goal.hyps) in
  let m = goal.l2y in
  StrMap.of_seq (List.to_seq (List.concat
    [ List.map (fun (s, ts) -> ts_name ts, Term.mk_Symb s) m.s2ts
    ; List.map (fun (t, ts) -> ts_name ts, t) m.t2ts
    ; List.map (fun (x, ts) -> ts_name ts, Term.mk_Vari x) m.v2ts
    ; List.map (fun (s, (ls, _)) -> ls_name ls, Term.mk_Symb s) m.s2ls
    ; List.map (fun (x, (ls, _)) -> ls_name ls, Term.mk_Vari x) m.v2ls
    ; List.map (fun (t, ls) -> ls_name ls, t) m.t2ls
    ; List.mapi hyp goal.why3_hyps ]))

(** An elaboration: a way to prove [source → target] for two types.
    [e ss ctx source target] is a proof term of that type in the context
    [ctx], if [e] applies. It is a plain term, checked by the kernel like
    any other. *)
type elaboration =
  Sig_state.t -> Term.ctxt -> Term.term -> Term.term -> Term.term option

(** A simplification: an elaboration for two types that differ by a rule of
    Why3's driver (e.g. [⊤ ∧ A] into [A]). The two types can be a hypothesis
    of the goal and the premise of the lemma that stands for it, the result
    of the lemma and the target of the goal, or the result of one lemma and
    the premise of another. *)
type simp =
  { name : string (** The name of the simplification, for the logs. *)
  ; prove : elaboration }

(** [attempt f] is [f ()]. If it is [None], what [f] changed in the timed
    references (e.g. the metavariables that it instantiated) is undone. *)
let attempt : (unit -> 'a option) -> 'a option = fun f ->
  let time = Time.save () in
  let r = f () in
  if Option.is_none r then Time.restore time;
  r

(** [proof s ss ctx source target] is the term written [s] in Lambdapi's
    syntax, if it has type [source → target] in the context [ctx]. [s] is
    read with the symbols in scope in [ss]. Its implicit arguments and its
    [_] are found by unification with the two types: this is what tells
    whether the proof applies.

    [proof s] is meant to be applied once, when a simplification is
    defined: [s] is then parsed only once, the first time that it is used,
    and scoped only once for each state [ss] (the simplifications of a goal
    all use the same state). What is done at each call is the type
    checking, which depends on the two types. *)
let proof : string -> elaboration = fun s ->
  let parsed =
    lazy (Parsing.Parser.Lp.parse_term_string (Pos.lexing_opt None) s) in
  (* The last state, with [s] scoped in it: [None] if [s] is not a term of
     this state, e.g. because a lemma is not in scope. The placeholders of
     the term become fresh metavariables each time that it is checked. *)
  let last = Stdlib.ref None in
  let scoped ss =
    match Stdlib.(!last) with
    | Some (ss', t) when ss' == ss -> t
    | _ ->
        let t =
          try
            let t = Lazy.force parsed in
            Some (Parsing.Scope.scope_term true ss Env.empty t)
          with Fatal(_, msg, _) ->
            log "simp: %s cannot be read: %s" s msg; None
        in
        Stdlib.(last := Some (ss, t)); t
  in
  fun ss ctx source target ->
  match scoped ss with
  | None -> None
  | Some t ->
      attempt (fun () ->
        let p = Term.new_problem () in
        match Infer.check_noexn p ctx t (Term.mk_Arro (source, target)) with
        | Some t
          when Unif.solve_noexn ~print:false p
               && !p.unsolved = []
               && Term.MetaSet.is_empty !p.metas -> Some t
        | _ -> None)

(** [script steps ss ctx source target] is the proof term of type
    [source → target] in the context [ctx] that the tactics [steps] build.
    [steps] is a series of tactics, in Lambdapi's syntax, that proves
    [target] with [h] the hypothesis of type [source]: it is the last one of
    the context of their goal, and hides a hypothesis of [ctx] with that
    name. The tactics run in a proof state of their own, and the term is the
    one that they give to its goal: like any proof, it is checked by the
    kernel. The result is [None] if a tactic fails or if a goal is left.

    As for [proof], [script steps] is meant to be applied once: the series
    is parsed once. Its terms are scoped by the tactics, each time they
    run. *)
let script : string -> elaboration = fun steps ->
  let parsed =
    lazy
      (let text = "symbol simp : TYPE ≔ begin " ^ steps ^ " end;" in
       try
         match Stream.next (Parsing.Parser.Lp.parse_string "simp" text) with
         | {elt = P_symbol {p_sym_prf = Some (prf, _); _}; _} -> Some prf
         | _ -> None
       with Fatal(_, msg, _) ->
         log "simp: %s cannot be read: %s" steps msg; None)
  in
  fun ss ctx source target ->
  match Lazy.force parsed with
  | None -> None
  | Some prf ->
      attempt (fun () ->
        try
          (* A goal of type [target] in [ctx] and [h : source], held by
             [m]. *)
          let h = Term.new_var "h" in
          let ctx = (h, source, None) :: ctx in
          let t = LibMeta.make (Term.new_problem ()) ctx target in
          let m = match t with Term.Meta (m, _) -> m | _ -> assert false in
          let ps =
            { Proof.proof_name = Pos.none "simp"
            ; proof_term = Some m
            ; proof_goals = [Goal.of_meta m] }
          in
          let ps = Stdlib.(!tactics) ss ps prf in
          if Proof.finished ps then
            Some (Term.mk_Abst (source, Term.bind_var h t))
          else None
        with Fatal _ -> None)

(** [rule name ~hyp ~goal] is the simplification [name] for a rule
    [F ↦ F'] of the driver, given its two elaborations: [hyp] proves
    [π F → π F'], which a hypothesis needs, and [goal] proves
    [π F' → π F], which the goal needs. Each one is a proof term (see
    [proof]) or a series of tactics (see [script]). *)
let rule : string -> hyp:elaboration -> goal:elaboration -> simp =
  fun name ~hyp ~goal ->
  let prove ss ctx source target =
    match hyp ss ctx source target with
    | Some _ as t -> t
    | None -> goal ss ctx source target
  in
  {name; prove}

(** [conv]: the two types are convertible, e.g. [A ⇒ ⊥ ↦ ¬ A]. *)
let conv : simp = {name = "conv"; prove = proof "λ h, h"}

(** [top_and] is [⊤ ∧ A ↦ A]. *)
let top_and : simp =
  rule "top_and"
    ~hyp:(proof "λ h : π (⊤ ∧ _), ∧ₑ₂ h") ~goal:(proof "λ h, ∧ᵢ ⊤ᵢ h")

(** [and_top] is [A ∧ ⊤ ↦ A]. *)
let and_top : simp =
  rule "and_top"
    ~hyp:(proof "λ h : π (_ ∧ ⊤), ∧ₑ₁ h") ~goal:(proof "λ h, ∧ᵢ h ⊤ᵢ")

(** [bot_and] is [⊥ ∧ A ↦ ⊥]. *)
let bot_and : simp =
  rule "bot_and"
    ~hyp:(proof "λ h : π (⊥ ∧ _), ∧ₑ₁ h")
    ~goal:(proof "λ h : π ⊥, ∧ᵢ h (⊥ₑ h)")

(** [and_bot] is [A ∧ ⊥ ↦ ⊥]. *)
let and_bot : simp =
  rule "and_bot"
    ~hyp:(proof "λ h : π (_ ∧ ⊥), ∧ₑ₂ h")
    ~goal:(proof "λ h : π ⊥, ∧ᵢ (⊥ₑ h) h")

(** [and_same] is [A ∧ A ↦ A]. [hyp] proves [π (A ∧ B) → π A] for every
    [B]. *)
let and_same : simp =
  rule "and_same" ~hyp:(proof "λ h, ∧ₑ₁ h") ~goal:(proof "λ h, ∧ᵢ h h")

(** [not_not] is [¬ ¬ A ↦ A]. [hyp] is the only elaboration that uses an
    axiom: ¬¬ₑ is proved from the excluded middle of Stdlib.Classic. *)
let not_not : simp =
  rule "not_not"
    ~hyp:(script "apply ¬¬ₑ; refine h")
    ~goal:(proof "λ h (k : π (¬ _)), k h")

(** The simplifications, in the order in which [simp] tries them. *)
let simps : simp list =
  [conv; top_and; and_top; bot_and; and_bot; and_same; not_not]

(** [simp ss ctx source target] is a proof term of type [source → target]
    in the context [ctx], given by the first simplification of [simps] that
    applies, if any. *)
let simp : elaboration = fun ss ctx source target ->
  let prove (s : simp) =
    let t = s.prove ss ctx source target in
    if Option.is_some t && Logger.log_enabled() then
      log "simp %s: %a → %a" s.name Print.term source Print.term target;
    t
  in
  List.find_map prove simps

(** Lifting of Carcara's commands. The symbols that Carcara declares for
    the terms of the goal (the keys of [names]) cannot be declared: the goal
    variables are not symbols. Their declarations are removed. The ones that
    stand for variables of the goal become the parameters of every lemma:
    all of them, used or not, since Carcara declares them before its
    lemmas. The proof of a lemma is not changed: it only starts with tactics
    that introduce the parameters and that give its meaning back to the
    name [t] of each previous lemma that it mentions, which is now
    [t x₁ … xₖ] where [x₁ … xₖ] are the parameters. The lemmas are also
    renamed when the current module already has a symbol of that name (e.g.
    the [t0] of a previous call of the tactic), with
    [Name.get_safe_prefix]. With "--no-sharing" (see [options]), the
    symbols that are declared are only lemmas, with a proof. *)
module Lift = struct
  open Pos
  open Parsing.Syntax

  (** [lift names sign cmds] lifts the lemmas of [cmds] over the symbols
      whose name is in [names], and gives them names that the signature
      [sign] does not have. It fails on a definition, which Carcara does not
      produce with "--no-sharing". *)
  let lift :
    Term.term StrMap.t -> Sign.t -> p_command list -> p_command list =
    fun names sign cmds ->
    (* The parameters: the variables of the goal that Carcara declares, with
       their types, in the order of the file. A symbol of the goal is not a
       parameter: the lemmas refer to the symbol itself, which assumes that
       the file is in the encoding of Carcara's library (the Stdlib), and
       that the symbol is in scope under this name (see
       [keep_goal_symbols]). *)
    let param cmd =
      match cmd.elt with
      | P_symbol {p_sym_nam = x; p_sym_typ = Some a; _} ->
          begin match StrMap.find_opt x.elt names with
          | None | Some (Term.Symb _) -> None
          | Some _ -> Some (x, a)
          end
      | _ -> None
    in
    let params = List.filter_map param cmds in
    let args = List.map (fun (x, a) -> [Some x], Some a, false) params in
    (* The tactics at the start of the proof of the lemma [cmd] at [pos],
       given the old and the new name of each previous lemma, last one
       first. A previous lemma that [cmd] does not mention gets no [set]
       step: with one for every lemma, the context of each goal, hence the
       cost of each tactic, grows with the file. *)
    let intro pos cmd previous =
      let mentioned =
        let add s (x : p_qident) = StrSet.add (snd x.elt) s in
        fold_idents add StrSet.empty [cmd]
      in
      let at x = Pos.make pos x in
      let ident x = at (P_Iden (at ([], x), false)) in
      let step t = Tactic (at t, []) in
      let applied t =
        List.fold_left (fun t (x, _) -> at (P_Appl (t, ident x.elt)))
          (ident t) params
      in
      let set (old, name) =
        if not (StrSet.mem old mentioned) || (params = [] && old = name)
        then None
        else Some (step (P_tac_set (at old, applied name)))
      in
      let assume =
        if params = [] then []
        else [step (P_tac_assume (List.map (fun (x, _) -> Some x) params))]
      in
      assume @ List.filter_rev_map set previous
    in
    (* For each root, the greatest index of the symbols of [sign]
       ([Name.add_name] would keep the last one instead). *)
    let add s _ used =
      let r, i = Name.root_and_index s in
      let greatest j = Some (match j with Some j -> max i j | None -> i) in
      StrMap.update r greatest used
    in
    let used = StrMap.fold add !(sign.sign_symbols) StrMap.empty in
    (* [previous] are the lemmas before [cmd], last one first. *)
    let command (used, previous, acc) cmd =
      match cmd.elt with
      | P_symbol {p_sym_nam = x; _} when StrMap.mem x.elt names ->
          used, previous, acc
      | P_symbol ps ->
          let old = ps.p_sym_nam.elt and pos = ps.p_sym_nam.pos in
          if ps.p_sym_trm <> None then
            fatal pos "Unexpected definition of %s (shared terms)." old;
          let name, used = Name.get_safe_prefix old used in
          let proof =
            match intro pos cmd previous, ps.p_sym_prf with
            | _, None -> None
            | [], prf -> prf
            | steps, Some ([], e) -> Some ([steps], e)
            | steps, Some (first :: others, e) ->
                Some ((steps @ first) :: others, e)
          in
          let ps =
            { ps with p_sym_nam = {ps.p_sym_nam with elt = name}
            ; p_sym_arg = args @ ps.p_sym_arg
            ; p_sym_prf = proof }
          in
          used, (old, name) :: previous, {cmd with elt = P_symbol ps} :: acc
      | _ -> used, previous, cmd :: acc
    in
    let _, _, acc = List.fold_left command (used, [], []) cmds in
    List.rev acc
end

(** [keep_goal_symbols names pos ss] is [ss] where each name of [names]
    that stands for a symbol of the goal refers to that symbol. The name
    is the one of the SMT-LIB problem (e.g. [ev_3] for [ev], see
    [Why3_tactic.fresh_id]), which the lemmas of the translation use: it
    is put in scope. A module that the translation opens may declare a
    symbol of that name: it would hide the symbol of the goal in the
    lemmas that follow, and a warning tells which names were redefined. *)
let keep_goal_symbols :
  Term.term StrMap.t -> Pos.popt -> Sig_state.t -> Sig_state.t =
  fun names pos ss ->
  let keep n t (ss : Sig_state.t) =
    match t, StrMap.find_opt n ss.in_scope with
    | Term.Symb s, Some s' when s' != s ->
        wrn pos "Caution: %s was redefined by %a. The symbol of the goal, \
                 %a.%s, is used."
          n Path.pp s'.sym_path Path.pp s.sym_path s.sym_name;
        {ss with in_scope = StrMap.add n s ss.in_scope}
    | Term.Symb s, None -> {ss with in_scope = StrMap.add n s ss.in_scope}
    | _ -> ss
  in
  StrMap.fold keep names ss

(** [handle_onfly_command names ss cmd] handles the command [cmd] in the
    state [ss]. A symbol whose name is in [names] (see [names]) stands for
    a term of the goal: it is skipped instead of declared, and it is kept
    in scope when a module is opened (see [keep_goal_symbols]). *)
let handle_onfly_command :
  Term.term StrMap.t -> Sig_state.t -> Parsing.Syntax.p_command
  -> Sig_state.t =
  fun names ss cmd ->
  match cmd with
  | {elt=P_symbol ps; _} when StrMap.mem ps.p_sym_nam.elt names -> ss
  | {elt=P_symbol ps; pos} when Sign.mem ss.signature ps.p_sym_nam.elt ->
      (* A symbol of Carcara (e.g. a step [t0]) with the name of a symbol
         of the current module: it does not stand for a term of the goal,
         and cannot be declared. [Lift] renames them, so this is not
         expected. *)
      fatal pos "Lambdapi's symbol %s clashes with a symbol of the module."
        ps.p_sym_nam.elt
  | {elt=P_require _; pos} ->
      keep_goal_symbols names pos (Stdlib.(!handle) ss cmd)
  | {elt=P_symbol _; _} ->
      (* Check the command and add it to [ss]. *)
      Stdlib.(!handle) ss cmd
  | {pos; _} ->
      fatal pos "Command not produced by Carcara's Lambdapi backend."

(** [inject names ss cmds] lifts the commands [cmds] (see [Lift]) and
    handles them one after the other, starting in the state [ss]. It
    returns the final state with the symbol of the last lemma, which is the
    theorem of the translation. If a command fails, what was added before
    it is undone, and the result is [None], with a message. *)
let inject :
  Term.term StrMap.t -> Sig_state.t -> Parsing.Syntax.p_commands
  -> (Sig_state.t * Term.sym) option =
  fun names ss cmds ->
  let time = Time.save () in
  try
    let rec to_list cmds =
      match Stream.next cmds with
      | cmd -> cmd :: to_list cmds
      | exception Stream.Failure -> []
    in
    let cmds = Lift.lift names ss.signature (to_list cmds) in
    if Logger.log_enabled() then
      List.iter (log "lifted: %a" Parsing.Pretty.command) cmds;
    let ss = List.fold_left (handle_onfly_command names) ss cmds in
    Console.out 1 (Color.blu "checked with sucess");
    let last th (cmd : Parsing.Syntax.p_command) =
      match cmd.elt with P_symbol ps -> Some ps.p_sym_nam.elt | _ -> th
    in
    Option.map (fun th -> ss, Sign.find ss.signature th)
      (List.fold_left last None cmds)
  with Fatal(_, msg, _) ->
    Time.restore time;
    Console.out 1 "Carcara: the translation cannot be checked: %s" msg;
    None

(** [bridges names ss pos goal th] logs, for debugging, what is missing to
    close [goal] with the theorem [th] of its translation, whose parameters
    are the constants of the problem then its premises (see [Lift]). One
    line for each of them and one for the result tell whether [simp]
    relates it to the goal, and what would have to be proved otherwise:
    - a constant: its type in the goal and the type of the parameter;
    - a premise [aN : π̇ (A ⸬ □)]: the type of the hypothesis of the goal
      that it stands for, and [π A];
    - the result: the type that the theorem proves, and the target of the
      goal. *)
let bridges :
  Term.term StrMap.t -> Sig_state.t -> Pos.popt -> goal -> Term.sym -> unit =
  fun names ss pos goal th ->
  let ctx = Env.to_ctxt goal.hyps in
  let bridge fmt = log ("%a bridge " ^^ fmt) Pos.pp pos in
  let report what source target =
    match simp ss ctx source target with
    | Some _ -> bridge "%s: ok" what
    | None ->
        bridge "%s: NEEDED | have: %a | need: %a" what
          Print.term source Print.term target
  in
  (* [args s t] are the arguments of [t] if its head is a symbol named
     [s]. *)
  let args s t =
    match Term.get_args t with
    | Term.Symb {sym_name; _}, ts when sym_name = s -> Some ts
    | _ -> None
  in
  (* The formula [a] of the unit clause [π̇ (a ⸬ □)]. *)
  let unit_clause d =
    match args "π̇" d with
    | Some [l] ->
        begin match args "⸬" l with
        | Some ([a; tl] | [_; a; tl]) when Option.is_some (args "□" tl) ->
            Some a
        | _ -> None
        end
    | _ -> None
  in
  let prf = Term.mk_Symb (Builtin.get ss pos [] "Prf") in
  (* The type of the hypothesis of the goal that each premise stands for. *)
  let premises =
    let hyp i (name, _) =
      let _, a, _ = List.assoc name goal.hyps in
      premise i, a
    in
    List.mapi hyp goal.why3_hyps
  in
  let parameter x v d =
    match List.assoc_opt x premises with
    | Some h ->
        begin match unit_clause d with
        | Some a -> report ("premise " ^ x) h (Term.mk_Appl (prf, a))
        | None -> report ("premise " ^ x ^ " (no unit clause)") h d
        end
    | None ->
        begin match Infer.infer_noexn (Term.new_problem ()) ctx v with
        | Some (_, a) when Eval.eq_modulo ctx a d ->
            bridge "constant %s: ok" x
        | Some (_, a) ->
            bridge "constant %s: TYPE | have: %a | need: %a" x
              Print.term a Print.term d
        | None -> bridge "constant %s: not typable" x
        end
  in
  (* [a] is the type of [th] applied to its previous parameters. *)
  let rec go a =
    match Term.unfold a with
    | Term.Prod (d, b) ->
        let x = Term.binder_name b in
        begin match StrMap.find_opt x names with
        | Some v -> parameter x v d; go (Term.subst b v)
        | None -> bridge "parameter %s: no term of the goal" x
        end
    | _ -> report "result" a goal.target
  in
  go !(th.sym_type)

(** [replay ss pos ~goal ~problem ~output] translates with Carcara the
    Alethe proof printed by the prover in [output] for the SMT-LIB
    [problem], checks the translation in [ss] (see [inject]) and, when the
    logs are enabled, tells how its theorem relates to [goal] (see
    [bridges]). The translation is first tried strictly, then with
    "--admit-unsupported". The files are kept in a fresh temporary
    directory, which is logged. A warning tells when Carcara gives no
    translation. *)
let replay :
  Sig_state.t -> Pos.popt -> goal:goal -> problem:string -> output:string
  -> unit =
  fun ss pos ~goal ~problem ~output ->
  let names = names goal in
  if Logger.log_enabled() then begin
    (* [Print.ctxt] prints the types only with [print_domains]. *)
    let hyp ppf (n, (_, a, _)) = Base.out ppf "%s : %a" n Print.term a in
    log "goal: %a ⊢ %a" (List.pp hyp ", ") (List.rev goal.hyps)
      Print.term goal.target;
    let name ppf (n, t) = Base.out ppf "%s ↦ %a" n Print.term t in
    log "names: %a" (List.pp name ", ") (StrMap.bindings names)
  end;
  (* The files of this call, in a fresh temporary directory. *)
  let dir = Filename.temp_file "lambdapi_carcara_" "" in
  Sys.remove dir; Sys.mkdir dir 0o700;
  let file f = Filename.concat dir f in
  let write f s =
    Out_channel.with_open_bin (file f) (fun oc -> output_string oc s) in
  let read f =
    try In_channel.with_open_bin (file f) In_channel.input_all
    with Sys_error _ -> ""
  in
  write "problem.smt2" problem;
  (* Carcara reads the output of the prover from its answer on: the output
     may start with other messages, e.g. warnings of the dynamic linker. *)
  write "proof.alethe"
    (match List.split (fun l -> String.trim l = "unsat")
             (String.split_on_char '\n' output) with
     | _, l, ls -> String.concat "\n" (l :: ls)
     | exception Not_found -> output);
  (* [translate extra] runs Carcara with the options [extra], writing the
     translation in proof.lp and its messages in carcara.err. *)
  let translate extra =
    let args =
      ["translate"; "lambdapi"; file "proof.alethe"; file "problem.smt2"]
      @ options @ extra
    in
    let cmd =
      Filename.quote_command Stdlib.(!command) args
        ~stdout:(file "proof.lp") ~stderr:(file "carcara.err")
    in
    if Logger.log_enabled() then log "%s" cmd;
    Sys.command cmd = 0
  in
  (* The first line of the messages of the last run of Carcara, if any. *)
  let carcara_error () =
    List.find_opt (fun l -> l <> "")
      (List.map String.trim (String.split_on_char '\n' (read "carcara.err")))
  in
  (* Checks the translation that the last run of Carcara wrote. *)
  let check mode =
    if Logger.log_enabled() then
      log "%a translated (%s) in %s" Pos.pp pos mode dir;
    try
      let cmds = Parsing.Parser.parse_file (file "proof.lp") in
      match inject names ss cmds with
      | Some (ss, th) ->
          if Logger.log_enabled() then bridges names ss pos goal th
      | None -> ()
    with Fatal(_, msg, _) ->
      wrn pos "Carcara: the translation does not parse: %s" msg
  in
  let no_message = Option.get "no error message" in
  if translate [] then check "strict"
  else
    let reason = carcara_error () in
    if translate ["--admit-unsupported"] then
      check ("--admit-unsupported, strict failed: " ^ no_message reason)
    else
      let msg = Option.get (no_message reason) (carcara_error ()) in
      wrn pos "Carcara: no translation (files in %s): %s" dir msg
