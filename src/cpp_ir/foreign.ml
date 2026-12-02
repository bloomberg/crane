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

(** [pieces] without the parentheses around the whole of them, where their
    text opens with one that closes only at its end: [(%a0 + 1)] is
    [%a0 + 1].  A text quoting a character or a string is not read. *)
let unparenthesised (pieces : piece list) =
  let texts = List.filter_map (function Text s -> Some s | _ -> None) pieces in
  let quotes s = String.contains s '\'' || String.contains s '"' in
  (* The depth after each character of the texts in order; the whole is
     parenthesised when the depth first returns to zero at the last one. *)
  let closes_at_end =
    let total = List.fold_left (fun n s -> n + String.length s) 0 texts in
    let rec scan depth seen = function
      | [] -> false
      | s :: rest ->
        let rec go depth i =
          if i = String.length s then scan depth (seen + i) rest
          else
            let depth = match s.[i] with '(' -> depth + 1 | ')' -> depth - 1 | _ -> depth in
            if depth = 0 then seen + i + 1 = total else go depth (i + 1)
        in
        go depth 0
    in
    scan 0 0 texts
  in
  match (pieces, List.rev pieces) with
  | Text first :: _, Text last :: _
    when String.length first > 0 && first.[0] = '('
         && String.length last > 0 && last.[String.length last - 1] = ')'
         && (not (List.exists quotes texts)) && closes_at_end -> (
    let drop_first = function
      | Text s :: rest -> Text (String.sub s 1 (String.length s - 1)) :: rest
      | ps -> ps
    in
    match List.rev (drop_first pieces) with
    | Text s :: rest -> Some (List.rev (Text (String.sub s 0 (String.length s - 1)) :: rest))
    | _ -> None )
  | _ -> None

(** The values [pieces] write as a whole subscript, [%a0[%a1]]'s [1]: a
    value with an opening bracket right before it and a closing one right
    after. *)
let subscripts (pieces : piece list) =
  let rec go acc = function
    | Text before :: Value i :: (Text after :: _ as rest) ->
      let before = String.trim before and after = String.trim after in
      let opens = before <> "" && before.[String.length before - 1] = '[' in
      let closes = after <> "" && after.[0] = ']' in
      go (if opens && closes then i :: acc else acc) rest
    | _ :: rest -> go acc rest
    | [] -> acc
  in
  go [] pieces
