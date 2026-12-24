(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)


type mode =
  | Sequential
  | Reified

type operation =
  | Bind
  | Return

type effect_ = {operation : operation; mode : mode}

let mode_of_monad m = if Base.Table.is_monad_reified m then Reified else Sequential

let operation_of r =
  if Base.Table.is_bind r then Some Bind else if Base.Table.is_ret r then Some Return else None

type entry = {occurrence : Core.Occurrence.t; effect_ : effect_}

type t = entry list Core.Ref.User.Map.t

let empty = Core.Ref.User.Map.empty

let effect_of_global r =
  Option.map
    (fun operation ->
      {operation; mode = Option.cata mode_of_monad Sequential (Base.Table.monad_of_operation r)} )
    (operation_of r)

let analyze struc =
  let found = ref empty in
  let record (use : Core.Global_use.t) =
    match effect_of_global use.callee with
    | None -> ()
    | Some effect_ ->
      let e = {occurrence = Core.Global_use.occurrence use; effect_} in
      found :=
        Core.Ref.User.Map.update use.callee
          (fun l -> Some (e :: Option.default [] l))
          !found
  in
  let rec body = function
    | Core.Expr.Global use -> record use
    | a -> Base.Core_util.ast_iter body a
  in
  Core_passes.Modutil.struct_iter
    (fun d ->
      List.iter (fun (fd : Core.Recursion.Definition.t) -> body fd.body)
        (Base.Core_util.term_defs d))
    (fun _ -> ())
    (fun _ -> ())
    struc;
  !found

let equal =
  Core.Ref.User.Map.equal
    (List.equal (fun a b -> Core.Occurrence.equal a.occurrence b.occurrence && a.effect_ = b.effect_))

let found_count = Base.State.cell Base.State.Unit 0

(* A body's annotations may be rewritten before it is translated, which
   rebuilds every node, so the use's occurrence is what identifies it. *)
let lookup t (use : Core.Global_use.t) =
  match Core.Ref.User.Map.find_opt use.callee t with
  | None -> None
  | Some entries -> (
    let occurrence = Core.Global_use.occurrence use in
    match List.filter (fun e -> Core.Occurrence.equal e.occurrence occurrence) entries with
    | [] -> None
    | e :: rest when List.for_all (fun e' -> e'.effect_ = e.effect_) rest -> Some e.effect_
    | _ -> None )

let tally () = incr found_count

let report t =
  let n = Core.Ref.User.Map.fold (fun _ l acc -> acc + List.length l) t 0 in
  Printf.sprintf "effect operations: %d analysed; translation found %d" n !found_count
