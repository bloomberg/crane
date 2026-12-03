(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names

type scope = {
  module_ : ModPath.t;
  qualifier : string list;
}

let equal a b = ModPath.equal a.module_ b.module_ && List.equal String.equal a.qualifier b.qualifier
let qualifier s = String.concat "::" s.qualifier

type t = {
  scopes : (ModPath.t * scope) list;
  nested : ModPath.t list;
  templated : ModPath.t list;
  visibility : (ModPath.t * Base.Common.visibility) list;
  local_inductives : (ModPath.t * GlobRef.t list) list;
  frames : (ModPath.t * ModPath.t list) list;
}

let empty = {scopes = []; nested = []; templated = []; visibility = []; local_inductives = []; frames = []}

let equal_plans a b =
  List.equal (fun (mp, s) (mp', s') -> ModPath.equal mp mp' && equal s s') a.scopes b.scopes
  && List.equal ModPath.equal a.nested b.nested
  && List.equal ModPath.equal a.templated b.templated
  && List.equal
       (fun (mp, v) (mp', v') -> ModPath.equal mp mp' && Base.Common.equal_visibility v v')
       a.visibility b.visibility
  && List.equal
       (fun (mp, l) (mp', l') -> ModPath.equal mp mp' && List.equal GlobRef.UserOrd.equal l l')
       a.local_inductives b.local_inductives
  && List.equal
       (fun (mp, l) (mp', l') -> ModPath.equal mp mp' && List.equal ModPath.equal l l')
       a.frames b.frames

type bound = {
  scope_of : scope ModPath.Map.t;
  nested_in : ModPath.Set.t;
  templated_in : ModPath.Set.t;
  visibility_of : Base.Common.visibility ModPath.Map.t;
  local_inductives_of : GlobRef.t list ModPath.Map.t;
  frames_of : ModPath.t list ModPath.Map.t;
}

let set_of = List.fold_left (fun s mp -> ModPath.Set.add mp s) ModPath.Set.empty
let map_of l = List.fold_left (fun m (mp, x) -> ModPath.Map.add mp x m) ModPath.Map.empty l

let bound_of t =
  { scope_of = map_of t.scopes;
    nested_in = set_of t.nested;
    templated_in = set_of t.templated;
    visibility_of = map_of t.visibility;
    local_inductives_of = map_of t.local_inductives;
    frames_of = map_of t.frames }

let none = bound_of empty

let of_module b mp = ModPath.Map.find_opt mp b.scope_of
let nested b mp = ModPath.Set.mem mp b.nested_in
let templated b mp = ModPath.Set.mem mp b.templated_in
let visibility b mp = ModPath.Map.find_opt mp b.visibility_of
let local_inductives b mp = ModPath.Map.find_opt mp b.local_inductives_of
let frames b mp = ModPath.Map.find_opt mp b.frames_of

let of_declaration layout b r =
  let origin =
    match Base.Lifted.of_ref r with
    | Some helper -> (
      match Base.Lifted.origin helper with
      | Some o when Module_plan.is_namespace_scope_ref layout o -> None
      | origin -> origin )
    | None -> Some r
  in
  Option.bind origin (fun o -> of_module b (Base.Table.modpath_of_r o))
