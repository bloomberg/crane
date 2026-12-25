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
    read a partial entry.  Images are never evicted.

    Its subdirectories hold what lets a bake that misses do less:
    [objects], the compiled units ({!Bake_objects}), evicted when they pass
    a size; and [locks], through which bakes in several processes share one
    image ({!exclusively}) and one budget of compilers ({!slot}).  The locks
    are the system's ([lockf]), so a process that dies holds none. *)

let format = "crane-bake-cache 1"

(* Once each: a bake asks for the cache for every unit it compiles. *)
let warn =
  let given = Hashtbl.create 4 in
  fun msg ->
    if not (Hashtbl.mem given msg) then begin
      Hashtbl.add given msg ();
      Feedback.msg_warning Pp.(str "Crane Bake: " ++ strbrk msg)
    end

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

(* The subdirectory [name] of the cache, created if missing. *)
let subdir name =
  Option.bind (dir ()) (fun d ->
      let d = Filename.concat d name in
      match mkdir_p 0o700 d with () -> Some d | exception Unix.Unix_error _ -> None )

(** The address of [parts]: a digest of them, each with its length. *)
let address parts =
  let b = Buffer.create 1024 in
  List.iter
    (fun s ->
      Buffer.add_string b (string_of_int (String.length s));
      Buffer.add_char b ':';
      Buffer.add_string b s )
    parts;
  Digest.BLAKE256.to_hex (Digest.BLAKE256.string (Buffer.contents b))

(* Whether one of the compiler [flags] names a path relative to the working
   directory, which another bake may run in another of. *)
let names_relative_path flags =
  let joined = ["-I"; "-L"; "-F"; "-isystem"; "-iquote"; "-idirafter"; "-include"; "-imacros"] in
  List.exists
    (fun f ->
      if not (String.starts_with ~prefix:"-" f) then Filename.is_relative f
      else
        List.exists
          (fun p ->
            let n = String.length p in
            String.starts_with ~prefix:p f
            && String.length f > n
            && Filename.is_relative (String.sub f n (String.length f - n)) )
          joined )
    flags

(* The variables that change what [clang++] compiles, beyond its flags. *)
let compiler_variables =
  ["SDKROOT"; "MACOSX_DEPLOYMENT_TARGET"; "CPATH"; "CPLUS_INCLUDE_PATH"; "CCC_OVERRIDE_OPTIONS"]

(** What compiles a bake's units, but their text: the compiler, its flags
    ([user_flags] the user's among them) and the environment it reads. *)
let compilation ~flags ~user_flags =
  [ Bake_inputs.compiler ();
    Bake_inputs.env_flags ();
    (if Toolchain.is_bde () then "BDE " ^ Base.Table.bde_dir () else "");
    (if names_relative_path user_flags then Sys.getcwd () else "");
    string_of_int (List.length flags) ]
  @ flags
  @ List.map (fun v -> Option.default "" (Sys.getenv_opt v)) compiler_variables

(** [path], [generated] or a path under it, relative to it: the directory's
    own name is another in each bake. *)
let relative ~generated path =
  if String.equal path generated then "."
  else if Bake_inputs.has_prefix ~dir:generated path then
    let n = String.length generated + 1 in
    String.sub path n (String.length path - n)
  else path

(** The key of a bake whose extraction wrote the [files] under [generated],
    compiled as [compilation] says. *)
let key ~generated ~files ~symbol ~compilation =
  address
    ( format :: symbol
      :: compilation
    @ List.concat_map
        (fun p -> [relative ~generated p; Digest.file p])
        (List.sort String.compare files) )

(* An entry: the format line, then each field as its length on a line and
   its bytes.  [image] is the bytes of what is stored, an image or an
   object. *)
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

(** The image and inputs stored under [key] in the cache's directory [d], if
    there is an entry and none of its inputs has changed since; [digest]
    digests a file. *)
let find_in ?digest d key =
  match d with
  | None -> None
  | Some d -> (
    let path = Filename.concat d key in
    match In_channel.with_open_bin path In_channel.input_all with
    | exception Sys_error _ -> None
    | text -> (
      match decode text with
      | exception Malformed -> None
      | image, inputs -> (
        match Bake_inputs.changed_input ?digest ~runtime_root:(Bake_inputs.runtime_root ()) inputs with
        | None -> Some (image, inputs)
        | Some _ -> None ) ) )

(** Stores [image] and [inputs] under [key] in the cache's directory [d]; a
    cache that cannot be written is only warned of. *)
let store_in d key ~image inputs =
  match d with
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
    with Sys_error m | Unix.Unix_error (_, _, m) -> warn ("the cache could not be written (" ^ m ^ ").") )

let find key = find_in (dir ()) key
let store key ~image inputs = store_in (dir ()) key ~image inputs

(* The lock file [name], open; [None] without a cache. *)
let lock_file name =
  Option.bind (subdir "locks") (fun d ->
      match Unix.openfile (Filename.concat d name) [Unix.O_RDWR; Unix.O_CREAT; Unix.O_CLOEXEC] 0o600 with
      | fd -> Some fd
      | exception Unix.Unix_error _ -> None )

(** [f ()], while no other process is in [exclusively key]: of the bakes of
    one image that run at once, one computes it and the others find it.  The
    lock files are a fixed few, so two images may share one. *)
let exclusively key f =
  match lock_file ("image-" ^ String.sub key 0 2) with
  | None -> f ()
  | Some fd ->
    let rec lock () =
      try Unix.lockf fd Unix.F_LOCK 0 with
      | Unix.Unix_error (Unix.EINTR, _, _) -> lock ()
      (* A file system without locks. *)
      | Unix.Unix_error _ -> ()
    in
    Fun.protect
      ~finally:(fun () -> Unix.close fd)
      (fun () ->
        lock ();
        f () )

(** How many compilers a bake runs at once: [CRANE_BAKE_JOBS], else the
    processors there are, but no more than 8, for each may take a gigabyte. *)
let jobs () =
  let default = min 8 ((Domain.recommended_domain_count [@alert "-unstable"]) ()) in
  match Sys.getenv_opt "CRANE_BAKE_JOBS" with
  | None | Some "" -> default
  | Some s -> (
    match int_of_string_opt s with
    | Some n when n >= 1 -> n
    | _ ->
      warn ("CRANE_BAKE_JOBS is not a positive number; using " ^ string_of_int default ^ ".");
      default )

(** What admits each compiler of a bake beyond its first
    ({!Subprocess.run_pool}): one of [jobs () - 1] slots, which every bake
    using this cache shares, so that several builds at once run no more than
    that many between them, and one more each.  Without a cache the slots are
    this bake's own. *)
let slot () =
  let n = jobs () - 1 in
  (* A process's locks do not exclude itself: the slots it holds are kept
     here, and no other descriptor of a held one is opened, for closing it
     would release the lock. *)
  let held = Array.make (max n 0) false in
  let take i =
    if held.(i) then None
    else
      let taken release =
        held.(i) <- true;
        Some
          (fun () ->
            held.(i) <- false;
            release () )
      in
      match lock_file ("slot-" ^ string_of_int (i + 1)) with
      | None -> taken ignore
      | Some fd -> (
        match Unix.lockf fd Unix.F_TLOCK 0 with
        | () -> taken (fun () -> Unix.close fd)
        | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EACCES | Unix.EINTR), _, _) ->
          Unix.close fd;
          None
        | exception Unix.Unix_error _ ->
          Unix.close fd;
          taken ignore )
  in
  fun () ->
    let rec first i = if i >= n then None else match take i with None -> first (i + 1) | slot -> slot in
    first 0
