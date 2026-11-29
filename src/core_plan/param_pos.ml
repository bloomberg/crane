(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Positions in a callee's value-parameter list.  See [param_pos.mli]; the
    kinds are phantom, every position an [int] here. *)

type orig
type subst
type 'k pos = int
type 'k params = Core.Type.t list

(* The domains of [ty] up its arrow spine, [expand] applied at each step,
   the [Core.Type.Erased] ones dropped. *)
let collect ~expand ty =
  let rec go ty =
    match expand ty with
    | Core.Type.Arrow {parameter = t; result = rest} -> (
      match Base.Type_util.resolve_meta t with
      | Core.Type.Erased _ -> go rest
      | t -> t :: go rest )
    | _ -> []
  in
  go ty

let orig_params = collect
let subst_params = collect
let to_list l = l
let length = List.length
let nth l i = List.nth_opt l i
let positioned l = List.mapi (fun i t -> (i, t)) l
type regular_params = {given : int array; past_given : int}

let regular_params occupants =
  let rec go p acc = function
    | [] -> {given = Array.of_list (List.rev acc); past_given = p}
    | `Regular :: rest -> go (p + 1) (p :: acc) rest
    | `Dictionary :: rest -> go (p + 1) acc rest
    | `Nothing :: rest -> go p acc rest
  in
  go 0 [] occupants

let of_regular r i =
  let n = Array.length r.given in
  if i < n then r.given.(i) else r.past_given + (i - n)

let regular_of r p =
  match Array.find_index (Int.equal p) r.given with
  | Some _ as i -> i
  | None -> if p >= r.past_given then Some (Array.length r.given + p - r.past_given) else None

let subst_of_orig ~erased orig o =
  match List.nth_opt orig o with
  | None -> None
  | Some t when erased t -> None
  | Some _ ->
    let rec dropped k = function
      | t :: rest when k < o -> (if erased t then 1 else 0) + dropped (k + 1) rest
      | _ -> 0
    in
    Some (o - dropped 0 orig)

let subst_at_declared o = o
let of_receiver p = p

let source_index binder_tys o =
  let rec go i k = function
    | [] -> None
    | t :: rest -> (
      match Base.Type_util.resolve_meta t with
      | Core.Type.Erased _ -> go (i + 1) k rest
      | _ when k = o -> Some i
      | _ -> go (i + 1) (k + 1) rest )
  in
  go 0 0 binder_tys

let of_source_index binder_tys i =
  let erased t = match Base.Type_util.resolve_meta t with Core.Type.Erased _ -> true | _ -> false in
  let rec go j k = function
    | [] -> None
    | t :: _ when j = i -> if erased t then None else Some k
    | t :: rest -> go (j + 1) (if erased t then k else k + 1) rest
  in
  go 0 0 binder_tys

let equal = Int.equal
