(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A match on a variable already known to hold one constructor is that
    constructor's branch.  See [known_constructors.mli]. *)

open Names

(* What a branch knows of the value it matched: at the binder depth
   [matched] of the matched variable, the constructor, and the levels and
   types of its fields, in order.  A variable read at depth [d] as [Rel i]
   is at level [d - i]. *)
type fact = {matched : int; constructor : GlobRef.t; fields : (int * Core.Type.extracted) list}

(* Whether a field bound at [t] has lost its type: a read of it at a
   type a branch states would not fit. *)
let vague (t : Core.Type.extracted) = match t with Core.Type.Erased _ | Core.Type.Unknown -> true | _ -> false

(* The body of the branch of [branches] for [r], its binders read as
   [fields], at depth [d]; [None] where no branch binding every field
   matches [r] alone, reading each at the type it was bound at or at a
   generic one -- an inlined definition's -- that a stated type
   instantiates. *)
let known_branch d (branches : _ Core.Match.Branch.at array) r fields =
  let n = List.length fields in
  let branch =
    Array.find_opt
      (fun (b : _ Core.Match.Branch.at) ->
        match b.pattern with
        | Core.Pattern.Constructor {constructor; _} ->
          GlobRef.CanOrd.equal constructor r
          && Core.Pattern.binds_all n b.pattern
          && List.length b.binders = n
          && List.for_all Fun.id
               (List.mapi
                  (fun i ((_, t), (_, t')) ->
                    let t = Base.Type_util.resolve_meta t and t' = Base.Type_util.resolve_meta t' in
                    Base.Core_util.eq_core_type t t'
                    || (Base.Type_util.has_tvar t' && not (vague t))
                    || not (Base.Core_util.ast_occurs (n - i) b.body) )
                  (List.combine fields b.binders) )
        | _ -> false )
      branches
  in
  Option.map
    (fun (b : _ Core.Match.Branch.at) ->
      (* [Rel 1] of the body is its last field: substituted, the body is
         one binder shallower, and [Rel 1] the field before. *)
      let rec subst i body =
        if i = 0 then body
        else
          let level = fst (List.nth fields (i - 1)) in
          let var = Core.Expr.Bound_variable {index = d + i - 1 - level; occurrence = Core.Occurrence.fresh ()} in
          subst (i - 1) (Base.Core_util.ast_subst var body)
      in
      subst n b.body )
    branch

(* Whether [r] is a constructor of an inductive of several: a branch
   known for it drops the others.  A record's projections, one constructor
   taken apart again, are left as written. *)
let several = function
  | GlobRef.ConstructRef ((kn, i), _) -> ( match Base.Table.get_ind_nb_ctors_opt kn i with Some n -> n > 1 | None -> false )
  | _ -> false

let native_constructor = function
  | GlobRef.ConstructRef (ind, _) as ctor ->
    let owner = GlobRef.IndRef ind in
    not (Base.Table.is_custom owner || Base.Table.is_custom ctor || Base.Table.is_coinductive owner)
  | _ -> false

(* In a returning branch, replace an exact reconstruction with the original
   variable. Only look through tests of values already evaluated. *)
let rec preserve_original fact matched_type depth (body : Core.Expr.extracted) =
  match body with
  | Core.Expr.Construct {constructor; result_type; arguments; _}
    when GlobRef.CanOrd.equal constructor fact.constructor
         && Base.Core_util.eq_core_type
              (Base.Type_util.resolve_meta result_type) (Base.Type_util.resolve_meta matched_type)
         && List.compare_lengths arguments fact.fields = 0
         && List.for_all2
              (fun argument (level, _) ->
                match argument with
                | Core.Expr.Bound_variable {index; _} -> depth - index = level
                | _ -> false)
              arguments fact.fields ->
    Core.Expr.fresh_rel (depth - fact.matched)
  | Core.Expr.Match ({scrutinee = Core.Expr.Bound_variable _; branches; _} as m)
    when Array.for_all (fun (b : _ Core.Match.Branch.at) ->
      match b.pattern with
      | Core.Pattern.Constructor {constructor; _} -> native_constructor constructor
      | _ -> false) branches ->
    Core.Expr.Match
      {m with branches = Array.map (fun (b : _ Core.Match.Branch.at) ->
         {b with body = preserve_original fact matched_type (depth + List.length b.binders) b.body}) branches}
  | _ -> body


let rec expr facts d (e : Core.Expr.extracted) : Core.Expr.extracted =
  match e with
  | Core.Expr.Match ({scrutinee = Core.Expr.Bound_variable {index; _}; branches; _} as m) -> (
    let matched = d - index in
    let rest () = Core.Expr.Match {m with branches = Array.map (branch facts d matched m.scrutinee_type) branches} in
    match List.find_opt (fun f -> f.matched = matched) facts with
    | Some f -> ( match known_branch d branches f.constructor f.fields with Some body -> expr facts d body | None -> rest () )
    | None -> rest () )
  | e -> Base.Core_util.ast_map_lift (expr facts) d e

(* A branch of a match on the variable at [matched], at depth [d]: one
   binding every field of a constructor knows the variable holds it. *)
and branch facts d matched matched_type (b : _ Core.Match.Branch.at) =
  let n = List.length b.binders in
  match b.pattern with
  | Core.Pattern.Constructor {constructor; _} when Core.Pattern.binds_all n b.pattern ->
    let fact = {matched; constructor; fields = List.mapi (fun i (_, t) -> (d + i, t)) b.binders} in
    let facts = if several constructor then fact :: facts else facts in
    let body =
      if n > 0 && native_constructor constructor && not (List.exists (fun (_, ty) -> vague ty) fact.fields)
      then preserve_original fact matched_type (d + n) b.body
      else b.body
    in
    {b with body = expr facts (d + n) body}
  | _ -> {b with body = expr facts (d + n) b.body}

(* A structural rewrite whose branches all preserve every field is
   the identity by induction. This also covers branches that make
   several recursive calls, provided each call visits its own field. *)
let structural_identity (fd : Core.Recursion.Definition.extracted) =
  match fd.body, Base.Type_util.resolve_meta fd.type_ with
  | Core.Expr.Lambda ({parameter_type; body = Core.Expr.Match
      {scrutinee = Core.Expr.Bound_variable {index = 1; _}; scrutinee_type; branches; _}; _} as l),
    Core.Type.Arrow {result; _}
    when not (Base.Table.is_custom fd.entity)
         && Base.Core_util.type_maxvar fd.type_ = 0
         && Base.Core_util.eq_core_type (Base.Type_util.resolve_meta parameter_type) (Base.Type_util.resolve_meta result)
         && Base.Core_util.eq_core_type (Base.Type_util.resolve_meta parameter_type) (Base.Type_util.resolve_meta scrutinee_type) ->
    let recursive = ref false in
    let preserves (b : _ Core.Match.Branch.at) =
      let n = List.length b.binders in
      let ordinary_field (_, ty) =
        let ty = Base.Type_util.resolve_meta ty in
        Base.Core_util.eq_core_type ty (Base.Type_util.resolve_meta parameter_type)
        || match ty with
           | Core.Type.Global_app {head; type_arguments = []; _} ->
             if Base.Mapping_plan.is_type_head head then
               Option.has_some (Base.Mapping_plan.integer (Base.Mapping_plan.find head))
             else Base.Table.is_enum_inductive head && not (Base.Table.is_custom head)
           | _ -> false
      in
      match b.pattern with
      | Core.Pattern.Constructor {constructor; _}
        when native_constructor constructor && Core.Pattern.binds_all n b.pattern
             && List.for_all ordinary_field b.binders ->
        (match b.body with
         | Core.Expr.Bound_variable {index; _} -> index = n + 1
         | Core.Expr.Construct {constructor = rebuilt; arguments; result_type; _}
           when GlobRef.CanOrd.equal rebuilt constructor
                && Base.Core_util.eq_core_type (Base.Type_util.resolve_meta result_type) (Base.Type_util.resolve_meta result)
                && List.length arguments = n ->
           List.for_all2 (fun (i, (_, ty)) argument ->
             let own_field = function Core.Expr.Bound_variable {index; _} -> index = n - i | _ -> false in
             match argument with
             | Core.Expr.Apply {callee = Core.Expr.Global use; arguments = [child]}
               when GlobRef.CanOrd.equal fd.entity use.callee
                    && Base.Core_util.eq_core_type (Base.Type_util.resolve_meta ty) (Base.Type_util.resolve_meta parameter_type)
                    && own_field child ->
               recursive := true;
               true
             | e -> own_field e)
             (List.mapi (fun i b -> (i, b)) b.binders) arguments
         | _ -> false)
      | _ -> false
    in
    if Array.for_all preserves branches && !recursive then
      Some (Core.Decl.Value {entity = fd.entity; type_ = fd.type_;
                             body = Core.Expr.Lambda {l with body = Core.Expr.fresh_rel 1}})
    else None
  | _ -> None

let decl = function
  | Core.Decl.Value {entity = r; body = b; type_ = ty} -> Core.Decl.Value {entity = r; body = expr [] 0 b; type_ = ty}
  | Core.Decl.Recursive_group ({head; tail = []} as fds) ->
    (match structural_identity head with
     | Some d -> d
     | None -> Core.Decl.Recursive_group (Core.Nonempty.map
         (fun (fd : Core.Recursion.Definition.extracted) -> {fd with Core.Recursion.Definition.body = expr [] 0 fd.body})
         fds))
  | Core.Decl.Recursive_group fds ->
    Core.Decl.Recursive_group
      (Core.Nonempty.map
         (fun (fd : Core.Recursion.Definition.extracted) -> {fd with Core.Recursion.Definition.body = expr [] 0 fd.body})
         fds )
  | d -> d

let structure = Modutil.map_struct_decls decl
