(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The module plan and the layout its facts are folded into.  See
    [module_plan.mli]. *)

open Names

type wrapper_role = Own | Flattened | Bystander
type eponymous_record = {record : GlobRef.t; type_params : int}

type concept_scope = {functor_ : ModPath.t; args : ModPath.t list}

type t = {
  global_scope_enums : GlobRef.t list;
  concept_names : (GlobRef.t * string) list;
  modtype_concept_names : (ModPath.t * string) list;
  functor_app_sources : (ModPath.t * ModPath.t) list;
  eponymous_records : eponymous_record list;
  namespace_scope_refs : GlobRef.t list;
  wrappers : (ModPath.t * string * wrapper_role option) list;
  global_scope_types : GlobRef.t list;
  concept_prerequisites : Id.t list;
}

let empty =
  { global_scope_enums = [];
    concept_names = [];
    modtype_concept_names = [];
    functor_app_sources = [];
    eponymous_records = [];
    namespace_scope_refs = [];
    wrappers = [];
    global_scope_types = [];
    concept_prerequisites = [] }

let equal a b =
  let refs = List.equal GlobRef.UserOrd.equal in
  let pairs eq_k eq_v = List.equal (fun (k, v) (k', v') -> eq_k k k' && eq_v v v') in
  refs a.global_scope_enums b.global_scope_enums
  && pairs GlobRef.UserOrd.equal String.equal a.concept_names b.concept_names
  && pairs ModPath.equal String.equal a.modtype_concept_names b.modtype_concept_names
  && pairs ModPath.equal ModPath.equal a.functor_app_sources b.functor_app_sources
  && List.equal
       (fun e e' -> GlobRef.UserOrd.equal e.record e'.record && Int.equal e.type_params e'.type_params)
       a.eponymous_records b.eponymous_records
  && refs a.namespace_scope_refs b.namespace_scope_refs
  && List.equal
       (fun (mp, n, r) (mp', n', r') -> ModPath.equal mp mp' && String.equal n n' && r = r')
       a.wrappers b.wrappers
  && refs a.global_scope_types b.global_scope_types
  && List.equal Id.equal a.concept_prerequisites b.concept_prerequisites

type layout = {
  enums : Core.Ref.User.Set.t;
  concepts : string Core.Ref.User.Map.t;
  modtype_concepts : string ModPath.Map.t;
  app_sources : ModPath.t ModPath.Map.t;
  eponymous : Core.Ref.User.Set.t;
  eponymous_by_modpath : eponymous_record ModPath.Map.t;
  namespace_scope : Core.Ref.User.Set.t;
  wrapper_table : (string * wrapper_role) ModPath.Map.t;
  global_types : Core.Ref.User.Set.t;
  prerequisites : Id.Set.t;
}

let no_layout =
  { enums = Core.Ref.User.Set.empty;
    concepts = Core.Ref.User.Map.empty;
    modtype_concepts = ModPath.Map.empty;
    app_sources = ModPath.Map.empty;
    eponymous = Core.Ref.User.Set.empty;
    eponymous_by_modpath = ModPath.Map.empty;
    namespace_scope = Core.Ref.User.Set.empty;
    wrapper_table = ModPath.Map.empty;
    global_types = Core.Ref.User.Set.empty;
    prerequisites = Id.Set.empty }

let extend l f =
  let refs s rs = List.fold_left (fun s r -> Core.Ref.User.Set.add r s) s rs in
  let pairs add m kvs = List.fold_left (fun m (k, v) -> add k v m) m kvs in
  let eponymous_by_modpath =
    List.fold_left
      (fun m e ->
        match e.record with GlobRef.IndRef (ind, _) -> ModPath.Map.add (MutInd.modpath ind) e m | _ -> m )
      l.eponymous_by_modpath f.eponymous_records
  in
  let wrapper_table =
    List.fold_left
      (fun m (mp, name, role) ->
        (* A role not given keeps the one already recorded. *)
        let role =
          match (role, ModPath.Map.find_opt mp m) with
          | Some r, _ -> r
          | None, Some (_, r) -> r
          | None, None -> Own
        in
        ModPath.Map.add mp (name, role) m )
      l.wrapper_table f.wrappers
  in
  { enums = refs Core.Ref.User.Set.empty f.global_scope_enums;
    concepts = pairs Core.Ref.User.Map.add l.concepts f.concept_names;
    modtype_concepts = pairs ModPath.Map.add l.modtype_concepts f.modtype_concept_names;
    app_sources = pairs ModPath.Map.add l.app_sources f.functor_app_sources;
    eponymous = refs l.eponymous (List.map (fun e -> e.record) f.eponymous_records);
    eponymous_by_modpath;
    namespace_scope = refs l.namespace_scope f.namespace_scope_refs;
    wrapper_table;
    global_types = refs l.global_types f.global_scope_types;
    prerequisites = List.fold_left (fun s l -> Id.Set.add l s) l.prerequisites f.concept_prerequisites }

let for_next_unit l = {l with namespace_scope = Core.Ref.User.Set.empty; prerequisites = Id.Set.empty}

let is_global_scope_enum l r = Core.Ref.User.Set.mem r l.enums
let concept_name l r = Core.Ref.User.Map.find_opt r l.concepts
let modtype_concept_name l mp = ModPath.Map.find_opt mp l.modtype_concepts
let functor_app_source l mp = ModPath.Map.find_opt mp l.app_sources
let is_eponymous_record l r = Core.Ref.User.Set.mem r l.eponymous
let eponymous_record_containing l = function
  | GlobRef.ConstRef kn -> ModPath.Map.find_opt (Constant.modpath kn) l.eponymous_by_modpath
  | _ -> None
let is_namespace_scope_ref l r = Core.Ref.User.Set.mem r l.namespace_scope
let wrapper l mp = ModPath.Map.find_opt mp l.wrapper_table
let wrapper_struct l mp = Option.map fst (wrapper l mp)
let wrapper_role l mp = Option.map snd (wrapper l mp)
let is_global_scope_type l r = Core.Ref.User.Set.mem r l.global_types
let is_concept_prerequisite layout l = Id.Set.mem l layout.prerequisites
