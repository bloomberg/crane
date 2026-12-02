(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Template parameters named for the reader.  See [template_names.mli]. *)

open Names

type decl = Cpp_ir.Lowered.Decl.t
type params = Cpp_ir.Lowered.phase Cpp_ir.Template.parameters

(* The ordinal [n] of a parameter spelled positionally, [T<n>]. *)
let positional id =
  let s = Id.to_string id in
  if String.length s > 1 && s.[0] = 'T' then
    match int_of_string_opt (String.sub s 1 (String.length s - 1)) with
    | Some n when n > 0 && Id.equal id (Cpp_ir.Type.positional_id n) -> Some n
    | _ -> None
  else None

(* The binder names of [r]'s Rocq product spine, outermost first; empty
   where the environment does not hold [r]. *)
let spine_names r =
  match r with
  | Some (GlobRef.ConstRef c as r) when Environ.mem_constant c (Global.env ()) ->
    let env = Global.env () in
    let prods, _ = Reduction.whd_decompose_prod env (fst (Typeops.type_of_global_in_context env r)) in
    List.rev_map Context.Rel.Declaration.get_name prods
  | _ -> []

(* The Rocq name of the variable [n] of [r]'s scheme: the name of the binder
   it comes from. *)
let source_name r spine n =
  match Option.bind r Base.Core_util.recorded_schema with
  | None -> None
  | Some s -> (
    match Option.bind (Core.Scheme.Var.of_tvar (Core.Schema.id s) n) (Core.Schema.origin s) with
    | Some {binder; _} -> (
      match List.nth_opt spine (Core.Scheme.Binder.position binder) with
      | Some (Name.Name id) -> Some id
      | _ -> None )
    | None -> None )

let names (ps : params) = Id.Set.of_list (List.map snd ps)

let capitalised id = Id.of_string (String.capitalize_ascii (Id.to_string (Base.Common.cpp_id_of_id id)))

(* Whether [r] may be emitted into the struct of a parameterised inductive,
   which declares variables this declaration does not show: as its method,
   or as a member of the module named after it, case aside, which the
   inductive's struct is merged with. *)
let in_inductive_struct r =
  Base.Common.is_methodified_ref r
  ||
  match r with
  | GlobRef.ConstRef c -> (
    match Constant.modpath c with
    | ModPath.MPdot (_, l) as m ->
      let env = Global.env () in
      let s = Label.to_string l in
      List.exists
        (fun s ->
          let mind = MutInd.make2 m (Label.make s) in
          Environ.mem_mind mind env && (Environ.lookup_mind mind env).mind_nparams > 0)
        (List.sort_uniq String.compare
           [s; String.uncapitalize_ascii s; String.capitalize_ascii s; String.lowercase_ascii s])
    | _ -> false )
  | _ -> false

(* What a parameter is named after. *)
type origin =
  | Kept
  | Instance of GlobRef.t  (** an instance of this class *)
  | Variable of int  (** the variable of the declaration's scheme *)

(** The names [params], declared for [r] inside a scope declaring
    [taken], are given: a type class instance [<Class>I]; with [variables],
    a type variable its Rocq binder's name, capitalised, where that is
    free, or else [T<k>] numbered densely among those; each name clear of
    [taken] and of the others.  A struct's variables are left as they are:
    a member function declares its own beside them. *)
let renaming ?(variables = true) r taken (params : params) =
  let origin ((kind : _ Cpp_ir.Template.Parameter_kind.t), id) =
    match (kind, positional id) with
    | Concept (cls, _), _ when Base.Common.is_tc_instance_id id -> Instance cls
    | (Typename | Typename_default _ | Template _), Some n when variables -> Variable n
    | _ -> Kept
  in
  let params = List.map (fun p -> (snd p, origin p)) params in
  let taken = ref (List.fold_left (fun s (id, o) -> if o = Kept then Id.Set.add id s else s) taken params) in
  let take x = taken := Id.Set.add x !taken; x in
  let spine = lazy (spine_names r) in
  let chosen =
    List.map
      (fun (id, o) ->
        match o with
        | Kept -> (id, Some id)
        | Instance cls ->
          let base = Id.of_string (Id.to_string (capitalised (Nametab.basename_of_global cls)) ^ "I") in
          (id, Some (take (Base.Common.rename_id base !taken)))
        | Variable n -> (
          match Option.map capitalised (source_name r (Lazy.force spine) n) with
          | Some x when not (Id.Set.mem x !taken || Base.Common.is_reserved_cpp_name (Id.to_string x)) -> (id, Some (take x))
          | _ -> (id, None) ) )
      params
  in
  let dense = ref 0 in
  let rec next () =
    incr dense;
    let x = Cpp_ir.Type.positional_id !dense in
    if Id.Set.mem x !taken then next () else take x
  in
  List.filter_map
    (fun (id, name) ->
      let name = match name with Some x -> x | None -> next () in
      if Id.equal id name then None else Some (id, name) )
    chosen

(* Whether [d] writes a type constructor, which may go through a carrier
   holder: emission captures a holder's arguments and shares them between
   declarations by the variables' places, spelled as the first declaration
   to write it spells them ({!Emit.Leaf_plan}).  Such a declaration keeps
   its spelling. *)
let writes_carrier d =
  let found = ref false in
  let type_ = Cpp_ir.Types.map (fun (t : Cpp_ir.Lowered.Type.t) -> (match t with Type_constructor _ | Carrier_parameter -> found := true | _ -> ()); t) in
  let rec m = lazy (Cpp_ir.Map.make ~expr:(fun e -> Cpp_ir.Map.expr (Lazy.force m) e)
                      ~stmt:(fun s -> Cpp_ir.Map.stmt (Lazy.force m) s) ~type_ ())
  in
  ignore (Cpp_ir.Map.decl (Lazy.force m) d);
  !found

(* Every occurrence of a renamed parameter in [d], through [map]. *)
let rename map (ren : (Id.t * Id.t) list) d =
  if ren = [] then d
  else
    let renamed id = List.assoc_opt id ren in
    let type_ =
      Cpp_ir.Types.map (fun (t : Cpp_ir.Lowered.Type.t) ->
          match t with
          | Variable (Named id) -> Stdlib.Option.fold ~none:t ~some:(fun x -> Variable (Named x)) (renamed id)
          | Variable (Index (i, name)) -> (
            match renamed (Option.default (Cpp_ir.Type.positional_id i) name) with
            | Some x -> Variable (Index (i, Some x))
            | None -> t )
          | Instance (id, r) -> Stdlib.Option.fold ~none:t ~some:(fun x -> Instance (x, r)) (renamed id)
          | Named (id, ts) -> Stdlib.Option.fold ~none:t ~some:(fun x -> Named (x, ts)) (renamed id)
          | t -> t )
    in
    (* A dictionary qualifying a member call is written as a local,
       [_tcI0::hash(k)]; no variable is spelled like a parameter. *)
    let expr (e : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Expr.t =
      match e with Local id -> Stdlib.Option.fold ~none:e ~some:(fun x -> Local x) (renamed id) | e -> e
    in
    let rec m = lazy (Cpp_ir.Map.make ~expr:(fun e -> expr (Cpp_ir.Map.expr (Lazy.force m) e))
                        ~stmt:(fun s -> Cpp_ir.Map.stmt (Lazy.force m) s) ~type_ ())
    in
    map (Lazy.force m) d

let rename_params ren (ps : params) : params =
  List.map (fun (k, id) -> (k, Option.default id (List.assoc_opt id ren))) ps

(* A member function, inside a scope declaring [taken]. *)
let method_ taken (f : Cpp_ir.Lowered.phase Cpp_ir.Field.Method.t) =
  let ren = renaming f.globref taken f.type_params in
  let f = rename Cpp_ir.Map.method_ ren f in
  {f with type_params = rename_params ren f.type_params}

let rec member taken ((f, v, s) : Cpp_ir.Lowered.phase Cpp_ir.Field.member) : Cpp_ir.Lowered.phase Cpp_ir.Field.member =
  let f : _ Cpp_ir.Field.t =
    match f with
    | Method mt -> Method (method_ taken mt)
    | Out_of_line_declaration (Method mt) -> Out_of_line_declaration (Method (method_ taken mt))
    | Nested_struct (ctor, x, ms) -> Nested_struct (ctor, x, List.map (member taken) ms)
    | f -> f
  in
  (f, v, s)

(* A struct, inside a scope declaring [taken]: its own parameters across
   all of it, then each member function's inside it. *)
let struct_ taken (s : Cpp_ir.Lowered.phase Cpp_ir.Struct.t) =
  let ren = renaming ~variables:false (Some s.ref_) taken s.type_params in
  let s = rename Cpp_ir.Map.struct_ ren s in
  let type_params = rename_params ren s.type_params in
  {s with type_params; fields = List.map (member (Id.Set.union taken (names type_params))) s.fields}

let rec decl taken (d : decl) : decl =
  match d with
  | Template (ps, _, inner) ->
    let variables =
      match inner with
      | Function f -> not (in_inductive_struct (fst f.path.outer))
      | _ -> false
    in
    let ren = renaming ~variables (Cpp_ir.Globrefs.declared inner) taken ps in
    (match rename Cpp_ir.Map.decl ren d with
     | Template (ps, c, inner) ->
       let ps = rename_params ren ps in
       Template (ps, c, decl (Id.Set.union taken (names ps)) inner)
     | d -> d)
  | Namespace (w, ds) -> Namespace (w, List.map (decl taken) ds)
  | Struct s -> Struct (struct_ taken s)
  | Merged_struct_members s -> Merged_struct_members (struct_ taken s)
  | Struct_forward_declaration (ps, r) ->
    Struct_forward_declaration (rename_params (renaming ~variables:false (Some r) taken ps) ps, r)
  | Member_definition md ->
    let ren = renaming ~variables:false (Some md.owner) taken md.type_params in
    let md =
      rename
        (fun m (md : _ Cpp_ir.Member_definition.t) ->
          {md with member = Cpp_ir.Map.out_of_line m md.member; type_params = Cpp_ir.Map.template_parameters m md.type_params})
        ren md
    in
    let type_params = rename_params ren md.type_params in
    let member =
      match md.member with
      | Method mt -> Cpp_ir.Field.Out_of_line.Method (method_ (Id.Set.union taken (names type_params)) mt)
      | o -> o
    in
    Member_definition {md with type_params; member}
  | Function _ | Variable _ | Concept _ | Static_assert _ | Type_alias _ | Enum _ -> d

let decl d = if writes_carrier d then d else decl Id.Set.empty d
