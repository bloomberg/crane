(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The type declarations a unit generates that nothing it writes names.
    See [unused_types.mli]. *)

open Names
module P = Cpp_passes.Unit_program

(* The entity a type declaration is generated as, and every global naming
   it: the types of its packets, their constructors, its projections. *)
let candidate : _ Core.Module.Structure_item.at -> (Base.Entity_id.t * GlobRef.t list) option = function
  | Declaration (Inductive {entity = kn; definition = ind}) ->
    let packet i (pk : Core.Inductive.Packet.t) =
      GlobRef.IndRef (kn, i) :: List.init (Array.length pk.constructor_names) (fun j -> GlobRef.ConstructRef ((kn, i), j + 1))
    in
    let projections =
      match ind.kind with
      | Record fs | Type_class fs -> List.filter_map (fun (f : Core.Record.Field.t) -> f.projection) fs
      | Inductive | Coinductive -> []
    in
    Some
      ( Base.Entity_id.of_ref (GlobRef.IndRef (kn, 0)),
        List.concat (Array.to_list (Array.mapi packet ind.packets)) @ projections )
  | _ -> None

let type_entity i = Option.map fst (candidate i)

(* The type of a binder every declaration drops
   ({!Base.Type_util.declaration_drops_binder}): a class (not [unit], whose
   values a callable's type still spells) that holds only types ({!Base.Table.is_content_free_singleton}), the [ST.Refs] or
   [STM.TVars] a program is polymorphic in, however it is qualified. *)
let rec dropped_binder : _ Cpp_ir.Type.t -> bool = function
  | Instance (_, r) | Entity_application (r, [], []) -> Typeclasses.is_class r && Base.Table.is_content_free_singleton r
  | In_namespace (_, t) | Const t -> dropped_binder t
  | _ -> false

let decide ~prunable ~roots s (p : P.t) =
  let candidates =
    List.concat_map (fun (mp, sel) -> if prunable mp then List.filter_map (fun (_, i) -> candidate i) sel else []) s
  in
  (* By canonical name: a global is named through whatever alias of its
     module the code reaches it by. *)
  let named =
    List.fold_left
      (fun m (e, rs) -> List.fold_left (fun m r -> Core.Ref.Can.Map.add r e m) m rs)
      Core.Ref.Can.Map.empty candidates
  in
  let is_candidate e = List.exists (fun (e', _) -> Base.Entity_id.equal e e') candidates in
  let owner (id : P.id) =
    match id.owner with
    | Source e -> Some e
    | Generated g -> Base.Generated_entity_id.owner g
  in
  let declarations e =
    List.filter (fun (d : P.declaration) -> match owner d.id with Some e' -> Base.Entity_id.equal e e' | None -> false) (P.declarations p)
  in
  let written = ref Base.Entity_id.Set.empty in
  (* An inductive named by another kernel name than any candidate's -- the
     copy a module [Include]s, written as the inductive it is equivalent to
     -- keeps every candidate of its name. *)
  let same_label r =
    match r with
    | GlobRef.IndRef (kn, _) | GlobRef.ConstructRef ((kn, _), _) ->
      List.filter_map
        (fun (e, _) ->
          match Base.Entity_id.to_ref e with
          | GlobRef.IndRef (kn', _) when Label.equal (MutInd.label kn) (MutInd.label kn') -> Some e
          | _ -> None )
        candidates
    | _ -> []
  in
  let rec global r =
    match Core.Ref.Can.Map.find_opt r named with
    | Some e -> entity e
    | None -> List.iter entity (same_label r)
  and entity e =
    if not (Base.Entity_id.Set.mem e !written) then begin
      written := Base.Entity_id.Set.add e !written;
      List.iter declaration (declarations e)
    end
  (* Every global a declaration names anywhere ({!Cpp_ir.Globrefs.iter}): a
     concept constraining a template parameter names its class, a type
     constructor the carrier alias written for it names its arguments. *)
  and declaration (d : P.declaration) =
    Cpp_ir.Globrefs.iter ~everywhere:true ~dropped_binder global d.finished in
  List.iter global roots;
  List.iter
    (fun (d : P.declaration) -> match owner d.id with Some e when is_candidate e -> () | _ -> declaration d)
    (P.declarations p);
  List.fold_left
    (fun unused (e, _) -> if Base.Entity_id.Set.mem e !written then unused else Base.Entity_id.Set.add e unused)
    Base.Entity_id.Set.empty candidates

let without unused s =
  if Base.Entity_id.Set.is_empty unused then s
  else
    List.map
      (fun (mp, sel) ->
        ( mp,
          List.filter
            (fun (_, i) -> match candidate i with Some (e, _) -> not (Base.Entity_id.Set.mem e unused) | None -> true)
            sel ))
      s

let unused_in ~written s =
  let entities s =
    List.fold_left
      (fun acc (_, sel) -> List.fold_left (fun acc (_, i) -> match type_entity i with Some e -> Base.Entity_id.Set.add e acc | None -> acc) acc sel)
      Base.Entity_id.Set.empty s
  in
  Base.Entity_id.Set.diff (entities s) (entities written)

let analysis_without unused (a : Core_plan.Structure.t) =
  if Base.Entity_id.Set.is_empty unused then a
  else
    let kept (_, i) = match type_entity i with Some e -> not (Base.Entity_id.Set.mem e unused) | None -> true in
    let enum_kept = function
      | GlobRef.IndRef (kn, _) -> not (Base.Entity_id.Set.mem (Base.Entity_id.of_ref (GlobRef.IndRef (kn, 0))) unused)
      | _ -> true
    in
    { a with
      sorted_modules = List.map (fun (m : Core_plan.Structure.module_info) -> {m with sels = List.filter kept m.sels}) a.sorted_modules;
      global_scope_enums = List.filter enum_kept a.global_scope_enums }
