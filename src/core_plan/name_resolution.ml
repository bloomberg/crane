(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A per-extraction cache of how each inductive type is rendered.  See
    [name_resolution.mli].

    IMPORTANT: This module must NOT call Base.Common.pp_global or
    Base.Common.pp_global_name during [create], because those functions have side
    effects on the Base.Common.ml renaming tables. Calling them at cache-creation
    time (before normal rendering) would trigger premature renaming entries and
    produce different output. *)

open Names
open Base.Table
module Kind = Cpp_ir.Inductive.Kind

(** Name resolution cache: the inductive kind of each scanned inductive,
    indexed by GlobRef. *)
type t = {ind_kinds : Kind.t Core.Ref.User.Tbl.t}

type answer =
  | Unit of Kind.t
  | External

(** Retrieves the inductive kind classification for a type reference. Returns
    None if the reference is not an inductive type. *)
let get_ind_kind t r = Core.Ref.User.Tbl.find_opt t.ind_kinds r

(* The scan reaches every inductive the structure declares -- its matches
   name every form a structure, a module expression and a module type
   take -- so one it did not see is declared elsewhere. *)
let classify t r = match get_ind_kind t r with Some k -> Unit k | None -> External

(** Classifies packet [i] of an inductive using side-effect-free queries. *)
let classify_inductive layout (kn : MutInd.t) (i : int) (ind : Core.Inductive.t) : Kind.t =
  let ind_ref = GlobRef.IndRef (kn, i) in
  match ind.Core.Inductive.kind with
  | Core.Inductive.Kind.Inductive | Core.Inductive.Kind.Coinductive ->
    if is_enum_inductive ind_ref then Enum else Sum
  | Core.Inductive.Kind.Record fields ->
    let projections = List.map (fun (f : Core.Record.Field.t) -> f.projection) fields in
    if Module_plan.is_eponymous_record layout ind_ref then Eponymous_record projections
    else Record projections
  | Core.Inductive.Kind.Type_class fields ->
    Type_class (List.map (fun (f : Core.Record.Field.t) -> f.projection) fields)

(** Creates a name resolution cache from a Core structure. Pre-computes type
    classifications for every inductive the structure declares -- at top
    level, in a module, a functor's body or a module type -- without side
    effects. *)
let create layout s =
  let ind_kinds = Core.Ref.User.Tbl.create 64 in
  (* Pre-classify all inductive types using side-effect-free queries only. We do
     NOT call pp_global_name or pp_global here: those have side effects on
     Base.Common.ml's renaming tables that would change the output. *)
  let inductive kn (ind : Core.Inductive.t) =
    Array.iteri
      (fun i _p -> Core.Ref.User.Tbl.replace ind_kinds (GlobRef.IndRef (kn, i)) (classify_inductive layout kn i ind))
      ind.Core.Inductive.packets
  in
  let rec scan_sel sel =
    List.iter
      (fun (_l, se) ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) ->
          inductive kn ind
        | Core.Module.Structure_item.Declaration _ -> ()
        | Core.Module.Structure_item.Module m -> scan_expr m.Core.Module.expr; scan_type m.type_
        | Core.Module.Structure_item.Module_type t -> scan_type t )
      sel
  (* A functor's body is a structure like any other: its inductives are
     the unit's, written once in the functor's template. *)
  and scan_expr = function
    | Core.Module.Expr.Structure {items; _} -> scan_sel items
    | Core.Module.Expr.Functor {parameter_type; body; _} -> scan_type parameter_type; scan_expr body
    | Core.Module.Expr.Apply {functor_; argument} -> scan_expr functor_; scan_expr argument
    | Core.Module.Expr.Path _ -> ()
  (* A module type's inductives are written in its concept. *)
  and scan_type = function
    | Core.Module.Type.Signature {items; _} ->
      List.iter
        (fun (_l, item) ->
          match item with
          | Core.Module.Signature_item.Declaration (Core.Signature.Declaration.Inductive {entity = kn; definition = ind}) ->
            inductive kn ind
          | Core.Module.Signature_item.Declaration _ -> ()
          | Core.Module.Signature_item.Module t | Core.Module.Signature_item.Module_type t -> scan_type t )
        items
    | Core.Module.Type.Functor {parameter_type; result; _} -> scan_type parameter_type; scan_type result
    | Core.Module.Type.Refined {base; _} -> scan_type base
    | Core.Module.Type.Path _ -> ()
  in
  List.iter (fun (_mp, sel) -> scan_sel sel) s;
  {ind_kinds}
