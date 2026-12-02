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
  | Declaration (Type_alias {entity = r; _}) -> Some (Base.Entity_id.of_ref r, [r])
  | _ -> None

(* Every identifier [d] may name a type by alone, outside its globals: a
   promoted member, a local type, a member of a type, and each word of the
   C++ text a mapping or a name written verbatim holds. *)
let names_written_alone (d : Cpp_ir.Resolved.Decl.t) =
  let found = ref CString.Set.empty in
  let add_word w = found := CString.Set.add w !found in
  let add id = add_word (Id.to_string id) in
  let words s =
    let word = Buffer.create 16 in
    let flush () =
      if Buffer.length word > 0 then begin
        add_word (Buffer.contents word);
        Buffer.clear word
      end
    in
    String.iter
      (fun c ->
        match c with
        | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> Buffer.add_char word c
        | _ -> flush () )
      s;
    flush ()
  in
  let piece (p : Cpp_ir.Foreign.piece) = match p with Text s -> words s | _ -> () in
  let rec visitor = {Cpp_ir.Children.expr = (fun e -> expr e); stmt = (fun s -> Cpp_ir.Children.stmt visitor s); type_ = (fun t -> ty t)}
  and ty (t : Cpp_ir.Resolved.Type.t) =
    ( match t with
    | Promoted_member id | Named (id, _) | Member (_, id) -> add id
    | External (s, _) -> words s
    | Foreign f -> List.iter piece f.pieces
    | _ -> () );
    Cpp_ir.Children.type_children ty t
  and expr (e : Cpp_ir.Resolved.Expr.t) =
    ( match e with
    | Foreign_text s -> words s
    | Foreign (_, f) -> List.iter piece f.pieces
    | Type_member (_, id) -> add id
    | _ -> () );
    Cpp_ir.Children.expr visitor e
  in
  Cpp_ir.Children.decl visitor d;
  !found

let type_entity i = Option.map fst (candidate i)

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
    Cpp_ir.Globrefs.iter ~everywhere:true global d.finished in
  List.iter global roots;
  List.iter
    (fun (d : P.declaration) -> match owner d.id with Some e when is_candidate e -> () | _ -> declaration d)
    (P.declarations p);
  (* An alias may be named by its name alone ({!names_written_alone}),
     which no global records: one whose name anything holds is kept. *)
  let alone =
    lazy
      (List.fold_left
         (fun s (d : P.declaration) -> CString.Set.union s (names_written_alone d.finished))
         CString.Set.empty (P.declarations p) )
  in
  let named_alone e =
    match Base.Entity_id.to_ref e with
    | GlobRef.IndRef _ -> false
    | r -> CString.Set.mem (Base.Common.pp_global_name Base.Common.Type r) (Lazy.force alone)
  in
  List.fold_left
    (fun unused (e, _) ->
      if Base.Entity_id.Set.mem e !written || named_alone e then unused else Base.Entity_id.Set.add e unused)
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
