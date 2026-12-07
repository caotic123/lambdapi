(** Proof reconstruction through Carcara (experimental).

    When the why3 tactic gets an Alethe proof from CVC5 (see
    "--experimental-smt-proofs"), the proof and the SMT-LIB problem that Why3
    sent to CVC5 are handed to the Lambdapi backend of Carcara ("carcara
    translate lambdapi", from the fork NotBad4U/carcara, branch
    lambdapi-refactor). The Lambdapi file it produces is parsed, and its
    syntax tree is returned. *)

open Lplib
open Common
open Error
open Core

let log = Logger.make 'h' "carc" "Carcara reconstruction"
let log = log.pp
let command : string Stdlib.ref = Stdlib.ref "carcara"
(* "--no-sharing": every term is printed in full. Otherwise Carcara names
   each closed subterm with a definition [p_N], and its proofs unfold these
   names with "simplify p_N": once a definition is lifted (see [Lift]), its
   unfolding is an unreduced application, which the next tactic of the
   proof does not expect. *)
let options =
  ["--expand-let-bindings"; "--allow-int-real-subtyping"; "--no-sharing"]

(** [handle ss cmd] handles the command [cmd] in the state [ss], as in a
    file. It is [Command.handle], which this module cannot depend on: it is
    set by [Compile]. *)
let handle : (Sig_state.t -> Parsing.Syntax.p_command -> Sig_state.t)
    Stdlib.ref =
  Stdlib.ref (fun _ _ -> assert false)

(** The goal of a why3 call, after the introductions of the tactic. *)
type goal =
  { hyps : Env.env
  ; target : Term.term
  ; l2y : Why3_tactic.l2y
  ; why3_hyps : (string * Why3.Term.term) list
    (** In the order of the task: the N-th one is the Alethe assumption
        [aN]. *)
}

(** [names goal] maps the names that Carcara's translation declares to the
    terms of [goal] they stand for: the Why3 names of the symbols and
    variables of the goal (Carcara keeps the SMT-LIB names, which are the
    Why3 ones), and ["aN"] for the N-th hypothesis sent to the prover. *)
let names : goal -> Term.term Extra.StrMap.t = fun goal ->
  let open Extra in
  let ts_name ts = ts.Why3.Ty.ts_name.id_string in
  let ls_name ls = ls.Why3.Term.ls_name.id_string in
  let add f l m = List.fold_left (fun m x -> let n, t = f x in StrMap.add n t m) m l in
  let m = goal.l2y in
  StrMap.empty
  |> add (fun (s, ts) -> ts_name ts, Term.mk_Symb s) m.s2ts
  |> add (fun (t, ts) -> ts_name ts, t) m.t2ts
  |> add (fun (s, (ls, _)) -> ls_name ls, Term.mk_Symb s) m.s2ls
  |> add (fun (x, (ls, _)) -> ls_name ls, Term.mk_Vari x) m.v2ls
  |> add (fun (t, ls) -> ls_name ls, t) m.t2ls
  |> add (fun (i, (name, _)) ->
          let x, _, _ = List.assoc name goal.hyps in
          "a" ^ string_of_int i, Term.mk_Vari x)
       (List.mapi (fun i h -> i, h) goal.why3_hyps)

(** Lifting of Carcara's commands. The symbols that Carcara declares for
    the terms of the goal (the keys of [names]) cannot be declared: the goal
    variables are not symbols. Their declarations are removed. The ones that
    stand for variables of the goal become the parameters of every lemma:
    all of them, used or not, since Carcara declares them before its
    lemmas. The proof of a lemma is not changed: it only starts with tactics
    that introduce the parameters and that give its meaning back to the
    name [t] of each previous lemma, which is now [t x₁ … xₖ] where
    [x₁ … xₖ] are the parameters. The lemmas are also renamed when the
    current module already has a symbol of that name (e.g. the [t0] of a
    previous call of the tactic), with [Name.get_safe_prefix]. With
    "--no-sharing" (see [options]), the symbols that are declared are only
    lemmas, with a proof. *)
module Lift = struct
  open Pos
  open Parsing.Syntax
  open Extra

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
       that the symbol is in scope under this name. *)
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
    (* The tactics at the start of the proof of the lemma at [pos], given
       the old and the new name of each previous lemma. *)
    let intro pos previous =
      let ident x = Pos.make pos (P_Iden (Pos.make pos ([], x), false)) in
      let step t = Tactic (Pos.make pos t, []) in
      let applied t =
        let app t (x, _) = Pos.make pos (P_Appl (t, ident x.elt)) in
        List.fold_left app (ident t) params
      in
      let set (old, name) =
        if params = [] && old = name then None
        else Some (step (P_tac_set (Pos.make pos old, applied name)))
      in
      let assume =
        match params with
        | [] -> []
        | _ -> [step (P_tac_assume (List.map (fun (x, _) -> Some x) params))]
      in
      assume @ List.filter_map set previous
    in
    (* For each root, the greatest index of the symbols of [sign]
       ([Name.add_name] would keep the last one instead). *)
    let add s _ used =
      let r, i = Name.root_and_index s in
      let greatest j = Some (match j with Some j -> max i j | None -> i) in
      StrMap.update r greatest used
    in
    let used = StrMap.fold add Timed.(!(sign.sign_symbols)) StrMap.empty in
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
            match intro pos (List.rev previous), ps.p_sym_prf with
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

(** [handle_onfly_commands names cmds ss] handles the commands [cmds] in
    the state [ss]. A symbol whose name is in [names] (see [names]) stands
    for a term of the goal: it is skipped instead of declared. *)
let rec handle_onfly_commands :
  Term.term Extra.StrMap.t -> Parsing.Syntax.p_commands -> Sig_state.t
  -> Sig_state.t =
  fun names cmds ss ->
    match Stream.next cmds with
    | exception Stream.Failure -> ss
    | {elt=P_symbol ps; _} when Extra.StrMap.mem ps.p_sym_nam.elt names ->
        handle_onfly_commands names cmds ss
    | {elt=P_symbol ps; pos} when Sign.mem ss.signature ps.p_sym_nam.elt ->
        (* A symbol of Carcara (e.g. a step [t0]) with the name of a symbol
           of the current module: it does not stand for a term of the
           goal, and cannot be declared. [Lift] renames them, so this is
           not expected. *)
        fatal pos "Lambdapi's symbol %s clashes with a symbol of the module."
          ps.p_sym_nam.elt
    | {elt=P_require _ | P_symbol _; _} as cmd ->
        (* Check the command and add it to [ss]. *)
        handle_onfly_commands names cmds (Stdlib.(!handle) ss cmd)
    | {pos; _} ->
        fatal pos "Command not produced by Carcara's Lambdapi backend."

(** [inject names ss cmds] handles the commands [cmds] one after the other,
    starting in the state [ss], and returns the final state. If a command
    fails, what was added before it is undone, and the result is [None],
    with a warning. *)
let inject :
  Term.term Extra.StrMap.t -> Sig_state.t -> Parsing.Syntax.p_commands
  -> Sig_state.t option =
  fun names ss cmds ->
  let time = Timed.Time.save () in
  try
    let rec to_list cmds =
      match Stream.next cmds with
      | cmd -> cmd :: to_list cmds
      | exception Stream.Failure -> []
    in
    let cmds = Lift.lift names ss.signature (to_list cmds) in
    if Logger.log_enabled() then
      List.iter (log "lifted: %a" Parsing.Pretty.command) cmds;
    let cmds = Stream.of_list cmds in
    let ss = handle_onfly_commands names cmds ss in
    Console.out 1 (Color.blu "checked with sucess");
    Some ss
  with Fatal(_, msg, _) ->
    Timed.Time.restore time;
    Console.out 1 "Carcara: the translation cannot be checked: %s"
      msg;
    None

(** [output ss pos ~goal ~problem ~output] translates with Carcara the Alethe proof
    printed by the prover in [output] for the SMT-LIB [problem], and returns
    the stream of the commands of the Lambdapi file obtained. The
    translation is first tried strictly, then with "--admit-unsupported".
    The files are kept in a fresh temporary directory, which is logged. The
    result is [None], with a warning, if Carcara gives no translation or if
    its file cannot be opened. The stream is parsed lazily: a syntax error
    is raised when the stream is consumed. *)
let output :
  Sig_state.t -> Pos.popt -> goal:goal -> problem:string -> output:string
  -> Parsing.Syntax.p_commands option =
  fun ss pos ~goal ~problem ~output ->
  begin
    (* [Print.ctxt] prints the types only with [print_domains]. *)
    let hyp ppf (n, (_, a, _)) = Format.fprintf ppf "%s : %a" n Print.term a in
    log "goal: %a ⊢ %a" (List.pp hyp ", ") (List.rev goal.hyps)
      Print.term goal.target;
    let name ppf (n, t) = Format.fprintf ppf "%s ↦ %a" n Print.term t in
    log "names: %a" (List.pp name ", ")
      (Extra.StrMap.bindings (names goal))
  end;
  (* The files of this call, in a fresh temporary directory. *)
  let dir = Filename.temp_file "lambdapi_carcara_" "" in
  Sys.remove dir; Sys.mkdir dir 0o700;
  let file f = Filename.concat dir f in
  let write f s = Out_channel.with_open_bin (file f) (fun oc -> output_string oc s) in
  let read f =
    try In_channel.with_open_bin (file f) In_channel.input_all
    with Sys_error _ -> ""
  in
  write "problem.smt2" problem;
  (* Carcara reads the output of the prover from its answer on: the output
     may start with other messages, e.g. warnings of the dynamic linker. *)
  let rec from_unsat = function
    | l :: ls when String.trim l <> "unsat" -> from_unsat ls
    | ls -> ls
  in
  write "proof.alethe"
    (match from_unsat (String.split_on_char '\n' output) with
     | [] -> output
     | ls -> String.concat "\n" ls);
  (* [translate extra] runs Carcara with the options [extra], writing the
     translation in proof.lp and its messages in carcara.err. *)
  let translate extra =
    let args =
      ["translate"; "lambdapi"; file "proof.alethe"; file "problem.smt2"]
      @ options @ extra
    in
    let cmd =
      Filename.quote_command !command args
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
  let parse mode =
    if Logger.log_enabled() then
      log "%a translated (%s) in %s" Pos.pp pos mode dir;
    try 
      let ast = (Parsing.Parser.parse_file (file "proof.lp")) in
      ignore (inject (names goal) ss ast);
      Some(ast)
    with Fatal(_, msg, _) ->
      wrn pos "Carcara: the translation does not parse: %s" msg; None
  in
  let no_message = Option.value ~default:"no error message" in
  if translate [] then parse "strict"
  else
    let reason = carcara_error () in
    if translate ["--admit-unsupported"] then
      parse ("--admit-unsupported, strict failed: " ^ no_message reason)
    else
      let msg =
        match carcara_error () with Some m -> m | None -> no_message reason
      in
      wrn pos "Carcara: no translation (files in %s): %s" dir msg; None
