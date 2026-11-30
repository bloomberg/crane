(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Inline mappings' replacement text, classified and instantiated
    ({!Grammar.Foreign}). *)

include Grammar.Foreign

(** [linear t]: [t] names every argument at most once. *)
let linear t = List.for_all (fun n -> n <= 1) t.splices

(** How many times [t] evaluates argument [i]: an argument past the last one
    it names is the result's, once. *)
let evaluations t i = match List.nth_opt t.splices i with Some n -> n | None -> 1

(** The shape of a text that is the argument [passes_through] alone, or that reads
    the member [field] of its first argument. *)
let shape ~passes_through ~field =
  match (passes_through, field) with
  | Some 0, _ -> Identity
  | _, Some f -> Pair_projection f
  | _ -> Other

(** [template_of_text s] is the replacement text [s], classified: a text
    binding [%result] is a block, one with no placeholder a bare callee. *)
let template_of_text s =
  let contains sub =
    let n = String.length s and m = String.length sub in
    let rec at i = i + m <= n && (String.sub s i m = sub || at (i + 1)) in
    at 0
  in
  let holes = List.filter_map (function Foreign_template.Arg j -> Some j | _ -> None) (Foreign_template.term_template s) in
  let passes_through = Foreign_template.passes_through s in
  { text = s;
    form = (if contains "%result" then Block else if String.contains s '%' then Templated else Bare_callee);
    shape = shape ~passes_through ~field:(Foreign_template.pair_projection_field s);
    passes_through;
    splices = List.init (List.fold_left max (-1) holes + 1) (fun i -> List.length (List.filter (Int.equal i) holes)) }

(** [uninstantiated r] is the anomaly for an application of [r]'s mapping
    that places its arguments itself ({!Bare_callee}, {!Templated}) reaching
    a reader of settled declarations -- the printer, or what it names: those
    are instantiated before ({!Cpp_passes.Erasure.instantiate_foreign}), so meeting
    one means that pass was not run. *)
let uninstantiated r =
  CErrors.anomaly
    Pp.(str "a mapping's application reached the printer uninstantiated: " ++ Names.GlobRef.print r)
