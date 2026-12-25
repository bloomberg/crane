(* The objects bakes share, and the pool that compiles them: which objects
   are taken from the cache, that a changed header is seen, and that no more
   children run than there are slots. *)

open Crane_plugin
module Cache = Driver.Bake_cache
module Objects = Driver.Bake_objects

let check name cond =
  if not cond then (
    Printf.eprintf "bake_objects: %s\n" name;
    exit 1 )

let write path text = Out_channel.with_open_bin path (fun oc -> output_string oc text)
let read path = In_channel.with_open_bin path In_channel.input_all

let includes () =
  check "include lines"
    (Objects.included "#include \"A.h\"\n  # include <dir/B.h>\nint x; // #include \"C.h\"\n#define D\n"
    = ["A.h"; "B.h"])

(* A bake's directory: [a.cpp] includes [A.h], which includes [B.h];
   [c.cpp] includes no generated header.  Both read [outside]. *)
let objects () =
  let outside = Filename.concat (Filename.temp_dir "bake_objects" "") "outside.h" in
  write outside "// v1";
  let bake ?(b_header = "// b1") ?(extra_header = None) ?(unshown = false) ?(compilation = ["cc"]) () =
    let dir = Filename.temp_dir "bake_objects" "" in
    let file f = Filename.concat dir f in
    write (file "A.h") "#include \"B.h\"\n";
    write (file "B.h") b_header;
    write (file "a.cpp") "#include \"A.h\"\n";
    write (file "c.cpp") "int c;\n";
    Option.iter (fun h -> write (file h) "") extra_header;
    let headers = List.map file (["A.h"; "B.h"] @ Stdlib.Option.to_list extra_header) in
    let compiled = ref [] in
    let compile sources =
      List.iter
        (fun source ->
          let name = Filename.basename source in
          compiled := name :: !compiled;
          write (Objects.object_of source) ("object of " ^ name);
          let read =
            if name = "a.cpp" then [file "A.h"; file "B.h"] else if unshown then [file "B.h"] else []
          in
          write (Objects.depfile_of source) ("x.o: " ^ String.concat " " ((source :: read) @ [outside]) ^ "\n") )
        sources
    in
    let inputs =
      Objects.compile ~digest:(Driver.Bake_inputs.digests ()) ~generated:dir ~headers ~include_dirs:[dir]
        ~compilation ~compile [file "a.cpp"; file "c.cpp"]
    in
    check "an object for each source"
      (read (file "a.o") = "object of a.cpp" && read (file "c.o") = "object of c.cpp");
    check "the outside header is an input"
      (List.exists (fun (i : Base.Table.bake_input) -> i.file = outside) inputs);
    check "a generated header is not"
      (not (List.exists (fun (i : Base.Table.bake_input) -> Filename.basename i.file = "A.h") inputs));
    List.sort compare !compiled
  in
  let both = ["a.cpp"; "c.cpp"] in
  check "cold" (bake () = both);
  check "warm, from another directory" (bake () = []);
  check "a header included at depth changed" (bake ~b_header:"// b2" () = ["a.cpp"]);
  check "both versions kept" (bake () = []);
  check "other flags" (bake ~compilation:["cc"; "-O2"] () = both);
  write outside "// v2";
  check "an outside header changed" (bake () = both);
  check "kept again" (bake () = []);
  check "a generated header may hide one read" (bake ~extra_header:(Some "outside.h") () = both);
  (* What the include lines do not show is not kept. *)
  check "unshown" (bake ~unshown:true ~compilation:["unshown"] () = both);
  check "unshown, not kept" (bake ~compilation:["unshown"] () = ["c.cpp"]);
  Unix.putenv "CRANE_BAKE_CACHE" "off";
  check "without a cache" (bake () = both && bake () = both)

let sh script = ("/bin/sh", ["-c"; script], Filename.temp_file "bake_pool" ".err")

let pool () =
  let dir = Filename.temp_dir "bake_pool" "" in
  let running = ref 0 and most = ref 0 in
  let slot () =
    if !running >= 2 then None
    else begin
      incr running;
      most := max !most !running;
      Some (fun () -> decr running)
    end
  in
  let commands = List.init 9 (fun i -> sh (Printf.sprintf "sleep 0.05; echo %d >&2; : > %s/%d" i dir i)) in
  let statuses = Driver.Subprocess.run_pool ~slot commands in
  check "all ran" (List.for_all (( = ) (Some (Unix.WEXITED 0))) statuses && Array.length (Sys.readdir dir) = 9);
  check "each its own stderr" (List.for_all2 (fun (_, _, e) i -> read e = string_of_int i ^ "\n") commands (List.init 9 Fun.id));
  check "slots used and given back" (!most = 2 && !running = 0);
  check "no slots, still runs" (Driver.Subprocess.run_pool ~slot:(fun () -> None) [sh "true"; sh "true"] = [Some (WEXITED 0); Some (WEXITED 0)]);
  check "stops after a failure"
    (Driver.Subprocess.run_pool ~slot:(fun () -> None) [sh "true"; sh "exit 3"; sh "true"]
    = [Some (WEXITED 0); Some (WEXITED 3); None]);
  let started = Unix.gettimeofday () in
  let calls = ref 0 in
  check "an exception stops the children"
    ( match
        Driver.Subprocess.run_pool
          ~slot:(fun () -> incr calls; if !calls > 3 then raise Exit else None)
          [("/bin/sleep", ["30"], Filename.temp_file "bake_pool" ".err"); sh "true"]
      with
    | _ -> false
    | exception Exit -> Unix.gettimeofday () -. started < 10. )

(* Slots are shared with another process, and freed when it ends. *)
let slots () =
  Unix.putenv "CRANE_BAKE_JOBS" "3";
  let count () =
    let slot = Cache.slot () in
    let rec take n = match slot () with None -> (n, []) | Some r -> let n, l = take (n + 1) in (n, r :: l) in
    let n, releases = take 0 in
    List.iter (fun r -> r ()) releases;
    n
  in
  check "jobs - 1 slots" (count () = 2);
  let ready_r, ready_w = Unix.pipe () and done_r, done_w = Unix.pipe () in
  match Unix.fork () with
  | 0 ->
    Unix.close done_w;
    let taken = Cache.slot () () in
    ignore (Unix.write_substring ready_w (if taken = None then "n" else "y") 0 1);
    ignore (Unix.read done_r (Bytes.create 1) 0 1);
    Unix._exit 0
  | pid ->
    let b = Bytes.create 1 in
    ignore (Unix.read ready_r b 0 1);
    let left = count () in
    Unix.close done_w;
    ignore (Unix.waitpid [] pid);
    check "another process holds one" (Bytes.to_string b = "y" && left = 1);
    check "freed when it ended" (count () = 2)

let () =
  Unix.putenv "CRANE_BAKE_CACHE" (Filename.concat (Filename.temp_dir "bake_objects" "") "cache");
  includes ();
  pool ();
  slots ();
  check "relative paths"
    ( Cache.names_relative_path ["-Iinc"] && Cache.names_relative_path ["-isystem"; "inc"]
    && not (Cache.names_relative_path ["-I/usr/include"; "-lgmp"; "-isystem"; "/x"]) );
  objects ();
  print_endline "bake_objects: ok"
