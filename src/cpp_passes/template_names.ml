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
      let s = Id.to_string l in
      List.exists
        (fun s ->
          let mind = MutInd.make2 m (Id.of_string s) in
          Environ.mem_mind mind env && (Environ.lookup_mind mind env).mind_nparams > 0)
        (List.sort_uniq String.compare
           [s; String.uncapitalize_ascii s; String.capitalize_ascii s; String.lowercase_ascii s])
    | _ -> false )
  | _ -> false

(* Whether [id] is the type of a callable parameter as lowering names it,
   [F<k>] ({!Base.Common.fun_tparam_name}). *)
let is_callable_name id =
  let s = Id.to_string id in
  String.length s > 1 && s.[0] = 'F' && String.for_all (fun c -> c >= '0' && c <= '9') (String.sub s 1 (String.length s - 1))

(* What a parameter is named after. *)
type origin =
  | Kept
  | Invented of string  (** a name Crane made up, after its role *)
  | Callable  (** the type of a callable parameter, [F<k>] *)
  | Instance of GlobRef.t  (** an instance of this class *)
  | Variable of int  (** the variable of the declaration's scheme *)

(** The names [params], declared for [r] inside a scope declaring
    [taken], are given: a type class instance [<Class>I]; with [variables],
    a type variable its Rocq binder's name, capitalised, where that is
    free, or else [T<k>] numbered densely among those; each name clear of
    [taken] and of the others.  A struct's variables are left as they are:
    a member function declares its own beside them. *)
let renaming ?(variables = true) ?(callables = true) ~written r taken (params : params) =
  let origin ((kind : _ Cpp_ir.Template.Parameter_kind.t), id) =
    match (kind, positional id, Base.Generated_name.role_of id) with
    | Concept (cls, _), _, _ when Base.Common.is_tc_instance_id id -> Instance cls
    | (Typename | Typename_default _ | Template _), Some n, _ when variables -> Variable n
    | _, _, Some r -> Invented r
    | (Invocable _ | Typename), _, _ when callables && is_callable_name id -> Callable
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
        | Callable ->
          let avoid = Id.Set.union !taken written in
          let rec letter c =
            let x = Id.of_string (String.make 1 c) in
            if c < 'Z' && Id.Set.mem x avoid then letter (Char.chr (Char.code c + 1)) else x
          in
          (id, Some (take (Base.Common.rename_id (letter 'F') avoid)))
        | Invented role -> (id, Some (take (Base.Common.rename_id (Id.of_string role) (Id.Set.union !taken written))))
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
          (* A parameter a type spells by its text: a callable's in a
             deduced result type's default. *)
          | External (s, ts) when Base.Generated_name.plain s ->
            Stdlib.Option.fold ~none:t ~some:(fun x -> External (Id.to_string x, ts)) (renamed (Id.of_string s))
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

(* The invented names among [xs] ({!Base.Generated_name.role_of}) renamed
   after their roles, clear of [taken], [written] and each other. *)
let invented ~written taken xs =
  let taken = ref (Id.Set.union taken (Id.Set.of_list xs)) in
  List.filter_map
    (fun x ->
      match Base.Generated_name.role_of x with
      | Some role ->
        let y = Base.Common.rename_id (Id.of_string role) (Id.Set.union !taken written) in
        taken := Id.Set.add y !taken;
        Some (x, y)
      | None -> None )
    xs

(* The polymorphic lambdas of [d], through [map], with each parameter
   [taken] declares around them renamed clear of it: C++ lets no template
   parameter hide another. *)
let unshadowed map ~written taken d =
  let rec expr (e : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Expr.t =
    match Cpp_ir.Map.expr (Lazy.force m) e with
    | Lambda l when List.exists (fun x -> Id.Set.mem x taken) l.type_params ->
      let ren =
        List.filter_map
          (fun x -> if Id.Set.mem x taken then Some (x, Base.Common.rename_id x (Id.Set.union taken written)) else None)
          l.type_params
      in
      let l = rename Cpp_ir.Map.lambda ren l in
      Lambda {l with type_params = List.map (fun x -> Option.default x (List.assoc_opt x ren)) l.type_params}
    | e -> e
  and m = lazy (Cpp_ir.Map.make ~expr ~stmt:(fun s -> Cpp_ir.Map.stmt (Lazy.force m) s) ~type_:Fun.id ()) in
  map (Lazy.force m) d

(* A member function, inside a scope declaring [taken]. *)
let method_ ~written taken (f : Cpp_ir.Lowered.phase Cpp_ir.Field.Method.t) =
  let ren = renaming ~written f.globref taken f.type_params in
  let f = rename Cpp_ir.Map.method_ ren f in
  let type_params = rename_params ren f.type_params in
  unshadowed Cpp_ir.Map.method_ ~written (Id.Set.union taken (names type_params)) {f with type_params}

let rec member ~written taken ((f, v, s) : Cpp_ir.Lowered.phase Cpp_ir.Field.member) : Cpp_ir.Lowered.phase Cpp_ir.Field.member =
  let in_member ren f = match rename Cpp_ir.Map.member ren (f, v, s) with f, _, _ -> f in
  let f : _ Cpp_ir.Field.t =
    match f with
    | Method mt -> Method (method_ ~written taken mt)
    | Out_of_line_declaration (Method mt) -> Out_of_line_declaration (Method (method_ ~written taken mt))
    | Constructor {type_params = ps; _} | Nested_type_alias (ps, _, _) -> (
      let ren = renaming ~written None taken ps in
      match in_member ren f with
      | Constructor c -> Constructor {c with type_params = rename_params ren c.type_params}
      | Nested_type_alias (ps, x, t) -> Nested_type_alias (rename_params ren ps, x, t)
      | f -> f )
    | Deferred_struct ds -> (
      let ren = invented ~written taken (List.map fst ds.selves) in
      match in_member ren f with
      | Deferred_struct ds ->
        Deferred_struct {ds with selves = List.map (fun (x, t) -> (Option.default x (List.assoc_opt x ren), t)) ds.selves}
      | f -> f )
    | Nested_struct (ctor, x, ms) -> Nested_struct (ctor, x, List.map (member ~written taken) ms)
    | f -> f
  in
  (f, v, s)

(* A struct, inside a scope declaring [taken]: its own parameters across
   all of it, then each member function's inside it. *)
let struct_ ~written taken (s : Cpp_ir.Lowered.phase Cpp_ir.Struct.t) =
  let ren = renaming ~variables:false ~callables:false ~written (Some s.ref_) taken s.type_params in
  let s = rename Cpp_ir.Map.struct_ ren s in
  let type_params = rename_params ren s.type_params in
  {s with type_params; fields = List.map (member ~written (Id.Set.union taken (names type_params))) s.fields}

let rec decl ~written taken (d : decl) : decl =
  match d with
  | Template (ps, _, inner) ->
    let variables =
      match inner with
      | Function f -> not (in_inductive_struct (fst f.path.outer))
      | _ -> false
    in
    let ren = renaming ~variables ~written (Cpp_ir.Globrefs.declared inner) taken ps in
    (match rename Cpp_ir.Map.decl ren d with
     | Template (ps, c, inner) ->
       let ps = rename_params ren ps in
       let taken = Id.Set.union taken (names ps) in
       let inner =
         match inner with
         | Function _ | Variable _ -> unshadowed Cpp_ir.Map.decl ~written taken inner
         | _ -> inner
       in
       Template (ps, c, decl ~written taken inner)
     | d -> d)
  | Namespace (w, ds) -> Namespace (w, List.map (decl ~written taken) ds)
  | Struct s -> Struct (struct_ ~written taken s)
  | Merged_struct_members s -> Merged_struct_members (struct_ ~written taken s)
  | Struct_forward_declaration (ps, r) ->
    Struct_forward_declaration (rename_params (renaming ~variables:false ~callables:false ~written (Some r) taken ps) ps, r)
  | Type_alias a ->
    let ren = renaming ~written None taken (List.map (fun (k, x) -> (k, x)) a.type_params) in
    rename Cpp_ir.Map.decl ren (Type_alias {a with type_params = rename_params ren a.type_params})
  | Member_definition md ->
    let ren = renaming ~variables:false ~callables:false ~written (Some md.owner) taken md.type_params in
    let md =
      rename
        (fun m (md : _ Cpp_ir.Member_definition.t) ->
          {md with member = Cpp_ir.Map.out_of_line m md.member; type_params = Cpp_ir.Map.template_parameters m md.type_params})
        ren md
    in
    let type_params = rename_params ren md.type_params in
    let member =
      match md.member with
      | Method mt -> Cpp_ir.Field.Out_of_line.Method (method_ ~written (Id.Set.union taken (names type_params)) mt)
      | o -> o
    in
    Member_definition {md with type_params; member}
  | Function _ | Variable _ | Extern_variable _ | Concept _ | Static_assert _ | Enum _ -> d

(* Every name [d] writes: its types' variables and names, the globals it
   names, its locals and its structs' members.  An invented name renamed
   clear of them hides nothing it reads. *)
let written (d : decl) =
  let found = ref Id.Set.empty in
  let note x = found := Id.Set.add x !found in
  let global r = note (Base.Table.safe_basename_of_global r) in
  let type_ =
    Cpp_ir.Types.map (fun (t : Cpp_ir.Lowered.Type.t) ->
        ( match t with
        | Variable (Named x) | Variable (Index (_, Some x)) | Named (x, _) | Instance (x, _) -> note x
        | Variable (Index (i, None)) -> note (Cpp_ir.Type.positional_id i)
        | External (x, _) when Base.Generated_name.plain x -> note (Id.of_string x)
        | Entity_application (r, _, _) -> global r
        | _ -> () );
        t )
  in
  let expr (e : Cpp_ir.Lowered.Expr.t) =
    ( match e with
    | Local x | Member (_, x) | Access (_, _, x) | Scope (_, x, _) -> note x
    | Entity (r, _, _) | Own_member (r, _) -> global r
    | Lambda l -> List.iter note l.type_params
    | _ -> () );
    e
  in
  let field ((f, _, _) as m : Cpp_ir.Lowered.phase Cpp_ir.Field.member) =
    ( match f with
    | Data (x, _) | Nested_struct (_, x, _) | Nested_type_alias (_, x, _) -> note x
    | Deferred_struct ds -> note ds.name
    | Method mt -> note mt.name
    | _ -> () );
    m
  in
  let rec m =
    lazy (Cpp_ir.Map.make ~expr:(fun e -> expr (Cpp_ir.Map.expr (Lazy.force m) e))
            ~stmt:(fun s -> Cpp_ir.Map.stmt (Lazy.force m) s) ~type_ ())
  in
  ignore (Cpp_ir.Map.decl (Lazy.force m) d);
  let rec fields (d : decl) =
    match d with
    | Template (_, _, d) -> fields d
    | Namespace (_, ds) -> List.iter fields ds
    | Struct st | Merged_struct_members st -> List.iter (fun m -> ignore (members m)) st.fields
    | _ -> ()
  and members ((f, _, _) as m) =
    ignore (field m);
    match f with Cpp_ir.Field.Nested_struct (_, _, ms) -> List.iter (fun m -> ignore (members m)) ms | _ -> ()
  in
  fields d;
  !found

(* The polymorphic lambdas of [d] with their invented parameters renamed
   clear of [written]. *)
let lambdas ~written d =
  let rec expr (e : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Expr.t =
    match Cpp_ir.Map.expr (Lazy.force m) e with
    | Lambda l when List.exists (fun x -> Base.Generated_name.role_of x <> None) l.type_params ->
      let ren = invented ~written Id.Set.empty l.type_params in
      let l = rename Cpp_ir.Map.lambda ren l in
      Lambda {l with type_params = List.map (fun x -> Option.default x (List.assoc_opt x ren)) l.type_params}
    | e -> e
  and m = lazy (Cpp_ir.Map.make ~expr ~stmt:(fun s -> Cpp_ir.Map.stmt (Lazy.force m) s) ~type_:Fun.id ()) in
  Cpp_ir.Map.decl (Lazy.force m) d

let decl d =
  if writes_carrier d then d
  else
    let written = written d in
    lambdas ~written (decl ~written Id.Set.empty d)
