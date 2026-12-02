(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names

type t = {
  nil : GlobRef.t;
  cons : GlobRef.t;
  tail_first : bool;
}

let of_inductive r =
  match r with
  | GlobRef.IndRef ((kn, i) as ind) | GlobRef.ConstructRef ((kn, i) as ind, _) -> (
    let self = GlobRef.IndRef ind in
    let is_self ty =
      match Base.Core_util.core_resolve ty with
      | Core.Type.Global_app {head; _} -> GlobRef.CanOrd.equal head self
      | _ -> false
    in
    let fields j = Base.Table.get_ctor_ip_types_opt (GlobRef.ConstructRef (ind, j)) in
    let excluded =
      Base.Table.is_custom self || Base.Table.is_coinductive self || Base.Table.is_non_uniform_inductive self
    in
    match (excluded, Base.Table.get_ind_nb_ctors_opt kn i) with
    | false, Some 2 -> (
      let shape ~nil ~cons =
        match fields cons with
        | Some [a; b] when is_self a <> is_self b ->
          Some {nil = GlobRef.ConstructRef (ind, nil); cons = GlobRef.ConstructRef (ind, cons); tail_first = is_self a}
        | _ -> None
      in
      match (fields 1, fields 2) with
      | Some [], Some _ -> shape ~nil:1 ~cons:2
      | Some _, Some [] -> shape ~nil:2 ~cons:1
      | _ -> None )
    | _ -> None )
  | _ -> None
