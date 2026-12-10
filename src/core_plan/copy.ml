(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A copy of a Core term that is new terms.  See [core_copy.mli]. *)


(* [e] with each variable a use in it leaves rigid that [rigid] solves
   solved so. *)
let rec solve_rigid rigid e =
  let solves v (s : Core.Type.t Core.Scheme.slot) =
    match s.solution with Core.Scheme.Identity -> Option.has_some (rigid v) | Core.Scheme.Type _ -> false
  in
  match e with
  | Core.Expr.Global u -> (
    match Core.Global_use.instantiation u with
    | Some inst when Core.Scheme.Instantiation.exists solves inst ->
      Core.Expr.Global
        (Core.Global_use.polymorphic (Core.Global_use.callee u)
           (Core.Scheme.Instantiation.map_slots
              (fun v (s : Core.Type.t Core.Scheme.slot) ->
                match (s.solution, rigid v) with
                | Core.Scheme.Identity, Some t -> {s with solution = Core.Scheme.Type t}
                | _ -> s )
              inst ) )
    | _ -> e )
  | e -> Base.Core_util.ast_map (solve_rigid rigid) e

(* The callee's own open annotations and holes are renamed before [types]
   instantiates it: what the use solves a variable to belongs to the caller,
   whose open annotations are numbered apart from the callee's and may share
   a number with one of them. *)
let copy_with ~opens ~types ~rigid e =
  Core_passes.Fresh_occurrences.term
    (solve_rigid rigid (Base.Core_util.ast_map_types types (Base.Core_util.freshen_holes (Base.Core_util.freshen_opens opens e))))

(* A copy at no instantiation. *)
let copy ~opens = copy_with ~opens ~types:Fun.id ~rigid:(fun _ -> None)

(* What [use] solves its callee's variables to: a type for each annotation,
   and for each variable a rigid self-reference inside the callee leaves
   standing for itself, its solution if the use solves it. *)
let solutions use =
  match Core.Global_use.instantiation use with
  | None -> (Fun.id, fun _ -> None)
  | Some inst ->
    let scheme = Core.Scheme.Instantiation.scheme inst in
    let rigid v =
      Option.bind (Core.Scheme.Var.of_tvar scheme (Core.Scheme.Var.ordinal v)) (fun w ->
          match (Core.Scheme.Instantiation.slot inst w).solution with
          | Core.Scheme.Type t -> Some t
          | Core.Scheme.Identity -> None )
    in
    ((fun t -> (Base.Core_util.Partial.instantiate inst t : Core.Phase.frozen Base.Core_util.Partial.t :> Core.Type.t)), rigid)

let instance ~opens use body =
  let types, rigid = solutions use in
  copy_with ~opens ~types ~rigid body

(* The lambdas of the instantiated body are peeled one per declared domain;
   each argument then stands for its parameter, by substitution or a let. *)
let call ~opens ~ty use body args =
  let types, _ = solutions use in
  let ty = Base.Core_util.type_simpl (types ty) in
  let params, body = Base.Type_util.collect_typed_lams ty (instance ~opens use body) in
  let domains = Base.Type_util.core_domains ty in
  if List.length params <> List.length domains || List.length args <> List.length params then None
  else
    (* At the type {!Elaborate.declaration_scope} binds the parameter
       at, which is the type translation declares it with. *)
    let parameter_type annotated declared =
      match annotated with
      | Core.Type.Open _ -> declared
      | t -> Query.reconcile_parameter_type t declared
    in
    (* A parameter passed a variable, or an erased value, is read as it:
       bound by a let, it would be a copy of what the call passes. *)
    let rec bind lifted = function
      | [] -> body
      | (_, ((Core.Expr.Bound_variable _ | Core.Expr.Erased_value _) as a)) :: rest ->
        Base.Core_util.ast_subst (Base.Core_util.ast_lift lifted a) (bind (lifted + 1) rest)
      | (((x, annotated), declared), a) :: rest ->
        Core.Expr.Let {binder = x;
                       binder_type = parameter_type annotated declared;
                       value = Base.Core_util.ast_lift lifted a;
                       body = bind (lifted + 1) rest;
                       occurrence = Core.Occurrence.fresh ()}
    in
    Some (bind 0 (List.combine (List.combine (List.rev params) domains) args))
