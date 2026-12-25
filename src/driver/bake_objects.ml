(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The objects a [Crane Bake]'s units compile to, kept from one bake to the
    next.

    A bake extracts everything its constant depends on, so the bakes of a
    program's constants compile mostly the same units, as does a bake whose
    image {!Bake_cache} no longer has because one unit changed.  An object is
    kept under a digest of what it is compiled from: how
    ({!Bake_cache.compilation}), its source, and every generated header the
    source includes, at any depth.  The headers outside the bake are recorded
    with it and checked when it is taken, as an image's are
    ({!Bake_inputs}).

    Which generated headers a source includes is read off the [#include]
    lines.  The compiler's own list, known after compiling, has to agree: an
    object that read a generated header they do not show is not kept, and one
    that read a file of the name of a header the bake now generates is not
    taken. *)

(* The most the objects may take, in bytes; the least recently used go
   first. *)
let capacity = 2 * 1024 * 1024 * 1024

(** The names [text]'s [#include] lines give, without their directories. *)
let included text =
  List.filter_map
    (fun line ->
      let line = String.trim line in
      if not (String.starts_with ~prefix:"#" line) then None
      else
        let directive = String.trim (String.sub line 1 (String.length line - 1)) in
        if not (String.starts_with ~prefix:"include" directive) then None
        else
          let delimited opening closing =
            Option.bind (String.index_opt directive opening) (fun i ->
                Option.map
                  (fun j -> Filename.basename (String.sub directive (i + 1) (j - i - 1)))
                  (String.index_from_opt directive (i + 1) closing) )
          in
          match delimited '"' '"' with Some _ as name -> name | None -> delimited '<' '>' )
    (String.split_on_char '\n' text)

(** What each of the generated [headers] and any source includes of the
    [headers], at any depth: [closure headers source]. *)
let closure headers =
  let includes = Hashtbl.create 64 in
  let direct file =
    match Hashtbl.find_opt includes file with
    | Some l -> l
    | None ->
      let names = included (In_channel.with_open_bin file In_channel.input_all) in
      let l = List.filter (fun h -> List.mem (Filename.basename h) names) headers in
      Hashtbl.add includes file l;
      l
  in
  fun source ->
    let rec reach seen file =
      List.fold_left (fun seen h -> if List.mem h seen then seen else reach (h :: seen) h) seen (direct file)
    in
    List.sort String.compare (reach [] source)

let object_of source = Filename.chop_suffix source ".cpp" ^ ".o"
let depfile_of source = Filename.chop_suffix source ".cpp" ^ ".d"

(* Removes the least recently used objects of [d] past {!capacity}. *)
let trim d =
  let entries =
    Array.to_list (Sys.readdir d)
    |> List.filter_map (fun f ->
           let path = Filename.concat d f in
           match Unix.stat path with
           | {Unix.st_kind = Unix.S_REG; st_size; st_mtime; _} -> Some (st_mtime, st_size, path)
           | _ | (exception Unix.Unix_error _) -> None )
    |> List.sort (fun (a, _, _) (b, _, _) -> Float.compare b a)
  in
  ignore
    (List.fold_left
       (fun total (_, size, path) ->
         let total = total + size in
         if total > capacity then (try Sys.remove path with Sys_error _ -> ());
         total )
       0 entries)

(** Compiles each of [sources] to the object next to it, by [compile], but
    for those whose objects are kept; [headers] are the headers generated
    under [generated] beside them, and [include_dirs] the directories the
    compiler finds these in.  Returns the inputs the objects were compiled
    from ({!Bake_inputs.record}). *)
let compile ~digest ~generated ~headers ~include_dirs ~compilation ~compile sources =
  let d = Bake_cache.subdir "objects" in
  let relative = Bake_cache.relative ~generated in
  let reached = closure headers in
  let generated_names = List.map Filename.basename headers in
  let key source =
    let files = source :: reached source in
    Bake_cache.address
      ( "crane-bake-object 1" :: compilation
      @ (string_of_int (List.length include_dirs) :: List.map relative include_dirs)
      @ List.concat_map (fun p -> [relative p; digest p]) files )
  in
  let keyed = List.map (fun source -> (source, if d = None then "" else key source)) sources in
  let kept (source, key) =
    match Bake_cache.find_in ~digest d key with
    | Some (text, inputs)
      when not
             (List.exists
                (fun (i : Base.Table.bake_input) -> List.mem (Filename.basename i.file) generated_names)
                inputs) ->
      Out_channel.with_open_bin (object_of source) (fun oc -> output_string oc text);
      (* Used now, for {!trim}. *)
      Option.iter
        (fun d -> try Unix.utimes (Filename.concat d key) 0. 0. with Unix.Unix_error _ -> ())
        d;
      Either.Left inputs
    | _ -> Either.Right (source, key)
  in
  let found, missing = List.partition_map kept keyed in
  if missing <> [] then compile (List.map fst missing);
  let made =
    List.map
      (fun (source, key) ->
        let depfile = depfile_of source in
        let inputs = Bake_inputs.record ~digest ~generated [depfile] in
        let read =
          Bake_inputs.parse_depfile (In_channel.with_open_bin depfile In_channel.input_all)
          |> List.filter (Bake_inputs.has_prefix ~dir:generated)
        in
        let shown = source :: reached source in
        if d <> None && List.for_all (fun p -> List.mem p shown) read then
          Bake_cache.store_in d key
            ~image:(In_channel.with_open_bin (object_of source) In_channel.input_all)
            inputs;
        inputs )
      missing
  in
  if missing <> [] then Option.iter trim d;
  List.concat (found @ made)
