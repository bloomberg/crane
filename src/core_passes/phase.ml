(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)


type extracted = Core.Phase.extracted * [`Extracted]
type frozen = Core.Phase.frozen * [`Frozen]

type type_index = Core.Type.t Core.Ref.Can.Map.t

type normalizing = {
  structure : Core.Program.t;
  splices : Splices.t;
  types : type_index;
  opens : Base.Core_util.Supply.t;
}

(* What a program carries at its phase: nothing as extracted; frozen, the
   index of the types its globals are registered at, frozen with it, and
   the supply its open annotations go on being drawn from. *)
type _ facts =
  | No_facts : [`Extracted] facts
  | Frozen_facts : { types : type_index; opens : Base.Core_util.Supply.t } -> [`Frozen] facts

type 'phase program = Program : { structure : 'g Core.Program.at; facts : 't facts } -> ('g * 't) program

let extracted structure = Program { structure; facts = No_facts }
let structure (type g t) (Program p : (g * t) program) : g Core.Program.at = p.structure
let types (Program {facts = Frozen_facts f; _} : frozen program) = f.types
let open_supply (Program {facts = Frozen_facts f; _} : frozen program) = f.opens

let normalizing (Program {structure; facts = Frozen_facts f} : frozen program) =
  {structure; splices = Splices.empty; types = f.types; opens = f.opens}

let partition (type g t) keep (Program p : (g * t) program) : (g * t) program * (g * t) program =
  let kept, rest = List.partition (fun (mp, _) -> keep mp) p.structure in
  (Program { p with structure = kept }, Program { p with structure = rest })

let partition_items (type g t) keep (Program p : (g * t) program) : (g * t) program * (g * t) program =
  let split (mp, sel) =
    let kept, rest = List.partition (fun (_, item) -> keep mp item) sel in
    ((if kept = [] then [] else [(mp, kept)]), if rest = [] then [] else [(mp, rest)])
  in
  let kept, rest = List.split (List.map split p.structure) in
  (Program { p with structure = List.concat kept }, Program { p with structure = List.concat rest })

let modules (type g t) (Program p : (g * t) program) : (Names.ModPath.t * (g * t) program) list =
  List.map (fun ((mp, _) as m) -> (mp, Program { p with structure = [m] })) p.structure

(** [iter_types f p] calls [f] on every type annotation of the structure:
    declared types, the types bodies annotate, constructor argument types and
    type definitions. *)
let iter_types f (Program p : frozen program) =
  let visit_body b = ignore (Base.Core_util.ast_map_types (fun t -> f t; t) b) in
  let visit_ind (ind : Core.Inductive.t) =
    Array.iter
      (fun (pk : Core.Inductive.Packet.t) -> Array.iter (List.iter f) pk.constructor_argument_types)
      ind.packets
  in
  Modutil.struct_iter
    (function
      | Core.Decl.Inductive {definition = ind; _} -> visit_ind ind
      | Core.Decl.Type_alias {body = t; _} -> f t
      | (Core.Decl.Value _ | Core.Decl.Recursive_group _) as d ->
        List.iter (fun (fd : Core.Recursion.Definition.t) -> f fd.type_; visit_body fd.body) (Base.Core_util.term_defs d) )
    (function
      | Core.Signature.Declaration.Inductive {definition = ind; _} -> visit_ind ind
      | Core.Signature.Declaration.Type {body = t; _} -> Option.iter f t
      | Core.Signature.Declaration.Value {body = b; type_ = t; _} -> f t; visit_body b )
    (fun _ -> ())
    p.structure

module Opens = Hashtbl.Make (Core.Open)

let open_annotations p =
  let seen = Opens.create 16 in
  let rec walk = function
    | Core.Type.Open o -> Opens.replace seen o ()
    | Core.Type.Arrow {parameter = a; result = b} -> walk a; walk b
    | Core.Type.Global_app {type_arguments = ts; _} | Core.Type.Variable_app {arguments = ts; _} -> List.iter walk ts
    | Core.Type.Forall {body; _} | Core.Type.Boxed_quantifier {body; _} -> walk body
    | Core.Type.Variable _
    | Core.Type.Bound _ | Core.Type.Skolem _
    | Core.Type.Hole _
    | Core.Type.Meta _
    | Core.Type.Erased _
    | Core.Type.Unknown
    | Core.Type.Axiom
    | Core.Type.String -> ()
  in
  iter_types walk p;
  Opens.length seen

(* An anomaly: the program at [phase] breaks an invariant, [what] saying
   which. *)
let failure phase what =
  CErrors.anomaly Pp.(str ("Crane: the " ^ phase ^ " Core program " ^ what ^ "."))

let fail = failure "frozen"

(** [zonk p]: [p] frozen ({!Core.Freezer}) -- every solved metavariable
    replaced by its solution, every unsolved one by an open annotation, the
    same one for every annotation that shared the cell -- and with it the
    types its globals are registered at, which share cells with them.  An
    inductive needs nothing: its constructor types were frozen when they were
    stored. *)
let zonk (Program p : extracted program) : frozen program =
  let freezer = Core.Freezer.create () in
  let ty = Core.Freezer.type_ freezer and body = Core.Freezer.expr freezer in
  let decl = function
    | Core.Decl.Value {entity = r; body = b; type_ = t} -> Core.Decl.Value {entity = r; body = body b; type_ = ty t}
    | Core.Decl.Recursive_group fds ->
      Core.Decl.Recursive_group
        (Core.Nonempty.map
           (fun (fd : Core.Recursion.Definition.extracted) ->
             {fd with Core.Recursion.Definition.body = body fd.body; type_ = ty fd.type_} )
           fds )
    | Core.Decl.Type_alias {entity = r; parameters = vars; body = t} ->
      Core.Decl.Type_alias {entity = r; parameters = vars; body = ty t}
    | Core.Decl.Inductive {entity; definition} -> Core.Decl.Inductive {entity; definition}
  in
  let spec = function
    | Core.Signature.Declaration.Inductive {entity; definition} ->
      Core.Signature.Declaration.Inductive {entity; definition}
    | Core.Signature.Declaration.Type {entity = r; parameters = vars; body = t} ->
      Core.Signature.Declaration.Type {entity = r; parameters = vars; body = Option.map ty t}
    | Core.Signature.Declaration.Value {entity = r; body = b; type_ = t} ->
      Core.Signature.Declaration.Value {entity = r; body = body b; type_ = ty t}
  in
  let types = Base.Table.freeze_types ty in
  Program
    { structure = Core.Retype.program ~spec ~with_type:ty decl p.structure;
      facts = Frozen_facts {types; opens = Base.Core_util.current_supply ()} }

(** No reference is declared twice. *)
let check_declared_once (Program p : frozen program) =
  let declared = ref Core.Ref.User.Set.empty in
  let declare r =
    if Core.Ref.User.Set.mem r !declared then
      fail ("declares " ^ Pp.string_of_ppcmds (Printer.pr_global r) ^ " twice");
    declared := Core.Ref.User.Set.add r !declared
  in
  Modutil.struct_iter
    (function
      | Core.Decl.Inductive {entity = kn; definition = (ind : Core.Inductive.t)} ->
        Array.iteri (fun i _ -> declare (Names.GlobRef.IndRef (kn, i))) ind.packets
      | Core.Decl.Type_alias {entity = r; _} -> declare r
      | (Core.Decl.Value _ | Core.Decl.Recursive_group _) as d ->
        List.iter (fun (fd : Core.Recursion.Definition.t) -> declare fd.entity) (Base.Core_util.term_defs d) )
    (fun _ -> ())
    (fun _ -> ())
    p.structure

(** Every polymorphic use is instantiated at its callee's own scheme, the
    one {!Base.Core_util.reference_scheme} names, so that two readings of one
    callee's variables meet the same variables; and no instantiation holds a
    metavariable: extraction froze each into an immutable hole. *)
let check_instantiations (Program p : frozen program) =
  (* Frozen, a metavariable an instantiation held is an open annotation. *)
  let rec open_meta = function
    | Core.Type.Meta {contents = None} | Core.Type.Open _ -> true
    | Core.Type.Meta {contents = Some t} -> open_meta t
    | Core.Type.Arrow {parameter = a; result = b} -> open_meta a || open_meta b
    | Core.Type.Global_app {type_arguments = ts; _} | Core.Type.Variable_app {arguments = ts; _} ->
      List.exists open_meta ts
    | Core.Type.Forall {body; _} | Core.Type.Boxed_quantifier {body; _} -> open_meta body
    | Core.Type.Variable _
    | Core.Type.Bound _ | Core.Type.Skolem _
    | Core.Type.Hole _
    | Core.Type.Erased _
    | Core.Type.Unknown
    | Core.Type.Axiom
    | Core.Type.String -> false
  in
  let check_use use =
    let r = Core.Global_use.callee use in
    let name () = Pp.string_of_ppcmds (Printer.pr_global r) in
    Option.iter
      (fun inst ->
        let scheme = Core.Scheme.Instantiation.scheme inst in
        if not (Names.GlobRef.UserOrd.equal (Core.Scheme.Id.owner scheme) r) then
          fail ("instantiates a use of " ^ name () ^ " at another declaration's scheme");
        match Base.Core_util.reference_scheme r with
        | Some own when Core.Scheme.Id.equal own scheme -> ()
        | Some own when Core.Scheme.Id.arity own <> Core.Scheme.Id.arity scheme ->
          fail ("instantiates a use of " ^ name () ^ " at a scheme of another arity")
        | Some _ -> fail ("instantiates a use of " ^ name () ^ " at a scheme other than its own")
        | None -> () )
      (Core.Global_use.instantiation use);
    if Core.Global_use.exists_type open_meta use then
      fail ("holds a metavariable in the instantiation of a use of " ^ name ())
  in
  let rec check_body = function
    | Core.Expr.Global use as e -> check_use use; Base.Core_util.ast_iter check_body e
    | e -> Base.Core_util.ast_iter check_body e
  in
  Modutil.struct_iter
    (function
      | (Core.Decl.Value _ | Core.Decl.Recursive_group _) as d ->
        List.iter (fun (fd : Core.Recursion.Definition.t) -> check_body fd.body) (Base.Core_util.term_defs d)
      | Core.Decl.Inductive _ | Core.Decl.Type_alias _ -> () )
    (fun _ -> ())
    (fun _ -> ())
    p.structure

(** [f r what o] for every occurrence [o] the body of the definition [r]
    holds, [what] saying whose: a read's, a let's, a match's, a
    construction's, a coercion's, a fixpoint's or a global use's. *)
let iter_occurrences f (structure : Core.Program.t) =
  Modutil.struct_iter
    (function
      | (Core.Decl.Value _ | Core.Decl.Recursive_group _) as d ->
        List.iter
          (fun (fd : Core.Recursion.Definition.t) ->
            let rec walk e =
              ( match e with
              | Core.Expr.Bound_variable {occurrence = o; _} -> f fd.entity "read" o
              | Core.Expr.Let {occurrence = o; _} -> f fd.entity "let" o
              | Core.Expr.Match {occurrence = o; _} -> f fd.entity "match" o
              | Core.Expr.Construct {occurrence = o; _} -> f fd.entity "construction" o
              | Core.Expr.Coerce {occurrence = o; _}
              | Core.Expr.Boxed_value {occurrence = o; _}
              | Core.Expr.Lambda_group_barrier {occurrence = o; _} -> f fd.entity "coercion" o
              | Core.Expr.Fixpoint {occurrence = o; _}
              | Core.Expr.Cofixpoint {occurrence = o; _} -> f fd.entity "local fixpoint" o
              | Core.Expr.Global use -> f fd.entity "use" (Core.Global_use.occurrence use)
              | _ -> () );
              Base.Core_util.ast_iter walk e
            in
            walk fd.body )
          (Base.Core_util.term_defs d)
      | Core.Decl.Inductive _ | Core.Decl.Type_alias _ -> () )
    (fun _ -> ())
    (fun _ -> ())
    structure

(** No two terms of the program are one occurrence: every consumer keyed on
    occurrences -- the recursion plan's calls, ControlIR's turns, the
    ownership plan's reads, the C++ call a Core call makes -- reads each as
    one place in one definition. *)
let check_occurrences phase p =
  match Core.Occurrence.shared (fun visit -> iter_occurrences (fun _ _ o -> visit o) p) with
  | [] -> ()
  | o :: _ ->
    let holders = ref [] in
    iter_occurrences
      (fun r what o' ->
        if Core.Occurrence.equal o o' then
          holders := (what ^ " in " ^ Base.Table.kername_of_global r) :: !holders )
      p;
    failure phase ("holds one occurrence at several terms: " ^ String.concat ", " (List.rev !holders))

let freeze p =
  let p = zonk p in
  Core.Extracted.Meta.freeze ();
  if Sys.getenv_opt "CRANE_CHECK_IR" <> None then begin
    check_declared_once p;
    check_instantiations p;
    check_occurrences "frozen" (structure p)
  end;
  if Base.Pipeline_trace.enabled () then
    Base.Pipeline_trace.event "freeze" (Printf.sprintf "open annotations: %d" (open_annotations p));
  p

(** What normalizing [p] again changes: the top-level elements it would
    leave in another order, add or remove ([`Shape]), or else the ones it
    would rewrite, and whether it would decide the partners it splices
    alike. *)
let not_normal replay (p : normalizing) =
  let again = Base.Core_util.preserving_meta_supply (fun () -> replay p) in
  let before = Core.Fingerprint.elements p.structure and after = Core.Fingerprint.elements again.structure in
  if not (CList.equal Names.Id.equal (List.map fst before) (List.map fst after)) then
    `Shape (List.map fst before, List.map fst after)
  else
    `Elements
      ( List.filter_map
          (fun ((l, fp), (_, fp')) -> if Core.Fingerprint.equal fp fp' then None else Some l)
          (List.combine before after),
        Splices.equal p.splices again.splices )

let check_normal_form ~replay p =
  check_occurrences "normalized" p.structure;
  let ids l = String.concat ", " (List.map Names.Id.to_string l) in
  match not_normal replay p with
  | `Elements ([], true) -> ()
  | `Shape (before, after) ->
    failure "normalized"
      ("is not in normal form: normalizing it again changes its top-level elements from [" ^ ids before
     ^ "] to [" ^ ids after ^ "]")
  | `Elements (l :: _, _) ->
    failure "normalized" ("is not in normal form: normalizing " ^ Names.Id.to_string l ^ " again rewrites it")
  | `Elements ([], false) -> failure "normalized" "is not in normal form: normalizing it again splices partners otherwise"
