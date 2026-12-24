(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A cache of baked images, addressed by what determines them: a
    [Crane Bake] whose driver would be compiled from the same sources with the
    same flags and compiler finds the image an earlier bake wrote, and neither
    compiles nor runs anything.

    The key ({!key}) digests the files the extraction wrote (the unit and the
    driver, by their names relative to the bake's directory), the compiler
    flags, the compiler ([clang++ --version]), [CRANE_BAKE_FLAGS], the
    standard-library mode and the constant's image symbol.  It does not
    digest the headers outside the unit (Crane's runtime, a mapping's, the
    system's), which the key cannot list before compiling: an entry holds
    them as the bake that wrote it recorded them ({!Bake_inputs.record}), and
    {!find} takes the entry only when none of them has changed
    ({!Bake_inputs.changed_input}), as an extraction checks the image it
    emits.

    The cache is the directory [CRANE_BAKE_CACHE] names, else
    [$XDG_CACHE_HOME/crane-bake], else [~/.cache/crane-bake];
    [CRANE_BAKE_CACHE=off] turns it off.  An image is C++ that an extraction
    appends to the unit it writes, so the directory is used only if it is the
    user's own and no one else can write to it.  An entry is written to a
    temporary file and renamed into place, so bakes running at once never
    read a partial entry.  Nothing is evicted. *)

let format = "crane-bake-cache 1"

let warn msg = Feedback.msg_warning Pp.(str "Crane Bake: " ++ strbrk msg)

let configured_dir () =
  match Sys.getenv_opt "CRANE_BAKE_CACHE" with
  | Some ("off" | "0") -> None
  | Some d when d <> "" -> Some d
  | _ ->
    let absolute = function Some d when d <> "" && not (Filename.is_relative d) -> Some d | _ -> None in
    let base =
      match absolute (Sys.getenv_opt "XDG_CACHE_HOME") with
      | Some d -> Some d
      | None -> Option.map (fun h -> Filename.concat h ".cache") (absolute (Sys.getenv_opt "HOME"))
    in
    Option.map (fun b -> Filename.concat b "crane-bake") base

let rec mkdir_p perm d =
  if not (Sys.file_exists d) then begin
    mkdir_p 0o755 (Filename.dirname d);
    try Unix.mkdir d perm with Unix.Unix_error (Unix.EEXIST, _, _) -> ()
  end

(* The cache directory, created if missing; [None] if there is none, or it
   is not safe to read code from. *)
let dir () =
  match configured_dir () with
  | None -> None
  | Some d -> (
    match
      mkdir_p 0o700 d;
      Unix.stat d
    with
    | exception (Unix.Unix_error _ | Sys_error _) ->
      warn ("the cache directory " ^ d ^ " cannot be created; baking without it.");
      None
    | st when st.st_kind <> Unix.S_DIR || st.st_uid <> Unix.getuid () || st.st_perm land 0o022 <> 0 ->
      warn
        ( "the cache directory " ^ d
        ^ " is not a directory owned by this user and writable only by it; baking without it." );
      None
    | _ -> Some d )

(** The key of a bake whose extraction wrote the [files] under [generated],
    compiled with [flags]. *)
let key ~generated ~files ~symbol ~flags =
  let b = Buffer.create 1024 in
  let add s =
    Buffer.add_string b (string_of_int (String.length s));
    Buffer.add_char b ':';
    Buffer.add_string b s
  in
  let n = String.length generated in
  let relative p =
    if String.starts_with ~prefix:generated p then String.sub p n (String.length p - n) else p
  in
  add format;
  add symbol;
  add (Bake_inputs.compiler ());
  add (Bake_inputs.env_flags ());
  add (string_of_bool (Toolchain.is_bde ()));
  add (string_of_int (List.length flags));
  List.iter add flags;
  List.iter
    (fun p ->
      add (relative p);
      add (Digest.file p) )
    (List.sort String.compare files);
  Digest.BLAKE256.to_hex (Digest.BLAKE256.string (Buffer.contents b))

(* An entry: the format line, then each field as its length on a line and
   its bytes. *)
let encode ~image (inputs : Base.Table.bake_input list) =
  let b = Buffer.create (String.length image + 4096) in
  let field s =
    Buffer.add_string b (string_of_int (String.length s));
    Buffer.add_char b '\n';
    Buffer.add_string b s
  in
  Buffer.add_string b format;
  Buffer.add_char b '\n';
  field image;
  field (string_of_int (List.length inputs));
  List.iter
    (fun (i : Base.Table.bake_input) ->
      field i.file;
      field (string_of_bool i.in_runtime);
      field (Digest.to_hex i.digest) )
    inputs;
  Buffer.contents b

exception Malformed

let decode text =
  let pos = ref 0 in
  let line () =
    match String.index_from_opt text !pos '\n' with
    | None -> raise Malformed
    | Some j ->
      let l = String.sub text !pos (j - !pos) in
      pos := j + 1;
      l
  in
  let field () =
    let n = match int_of_string_opt (line ()) with Some n when n >= 0 -> n | _ -> raise Malformed in
    if !pos + n > String.length text then raise Malformed;
    let s = String.sub text !pos n in
    pos := !pos + n;
    s
  in
  if line () <> format then raise Malformed;
  let image = field () in
  let count = match int_of_string_opt (field ()) with Some n when n >= 0 -> n | _ -> raise Malformed in
  let inputs =
    List.init count (fun _ ->
        let file = field () in
        let in_runtime = match field () with "true" -> true | "false" -> false | _ -> raise Malformed in
        let digest = try Digest.of_hex (field ()) with Invalid_argument _ -> raise Malformed in
        {Base.Table.file; in_runtime; digest} )
  in
  if !pos <> String.length text then raise Malformed;
  (image, inputs)

(** The image and inputs stored under [key], if there is an entry and none of
    its inputs has changed since. *)
let find key =
  match dir () with
  | None -> None
  | Some d -> (
    let path = Filename.concat d key in
    match In_channel.with_open_bin path In_channel.input_all with
    | exception Sys_error _ -> None
    | text -> (
      match decode text with
      | exception Malformed -> None
      | image, inputs -> (
        match Bake_inputs.changed_input ~runtime_root:(Bake_inputs.runtime_root ()) inputs with
        | None -> Some (image, inputs)
        | Some _ -> None ) ) )

(** Stores [image] and [inputs] under [key]; a cache that cannot be written
    is only warned of. *)
let store key ~image inputs =
  match dir () with
  | None -> ()
  | Some d -> (
    try
      let tmp = Filename.temp_file ~temp_dir:d ".entry" ".tmp" in
      ( try
          Out_channel.with_open_bin tmp (fun oc -> output_string oc (encode ~image inputs));
          Unix.rename tmp (Filename.concat d key)
        with e ->
          (try Sys.remove tmp with Sys_error _ -> ());
          raise e )
    with Sys_error m | Unix.Unix_error (_, _, m) -> warn ("the image could not be cached (" ^ m ^ ").") )
