(** Two-phase parallel test execution.

    {2 Phase 1: Build}

    All test executables are compiled in a single [dune build] invocation,
    which lets dune's own scheduler maximise parallelism across Rocq
    extraction, C++ compilation, and linking.  A test that fails to extract
    or to compile is one dune reports an error in; that its [.t.exe] exists
    says nothing, since dune leaves the one an earlier build made.  The
    others are built again, and run only once dune has built them all.

    {2 Phase 2: Run}

    Successfully compiled executables are distributed across [N] forked
    worker processes.  Each worker runs its assigned tests sequentially
    and writes results to a temporary file using {!Marshal}.  The parent
    collects all result files after all workers exit.

    {2 Load balancing}

    A naive round-robin partition leads to poor utilisation when a few
    tests dominate runtime (e.g. concurrent STM hash map stress tests at
    ~17 s each).  Instead, we use a {b greedy longest-first} strategy:
    tests are sorted by estimated duration (longest first), then each
    test is assigned to the worker with the smallest accumulated load.
    Estimates come from a {b timing cache} that records wall-clock
    durations from previous runs.

    {2 Timing cache}

    Stored at [_build/.crane_test_times] (one line per test:
    ["category/name duration\n"]).  Lives inside [_build/] so that
    [dune clean] removes it.  The cache only affects scheduling order —
    it has no effect on which tests run or their pass/fail status.
    When saving, stale entries (tests that no longer exist on disk) are
    pruned by intersecting with the current test set. *)

open Types

(** [run_executable test_dir exe_name] forks a child that execs the test
    binary at [test_dir/exe_name], capturing stdout+stderr via a pipe.
    Returns [(passed, output, duration_seconds)].  The child's working
    directory is set to [test_dir] so that tests can access sibling files. *)
let run_executable test_dir exe_name =
  let exe_path = Filename.concat test_dir exe_name in
  let start_time = Unix.gettimeofday () in
  let read_fd, write_fd = Unix.pipe () in
  let pid = Unix.fork () in
  if pid = 0 then (
    Unix.close read_fd;
    Unix.dup2 write_fd Unix.stdout;
    Unix.dup2 write_fd Unix.stderr;
    Unix.close write_fd;
    Unix.chdir test_dir;
    try Unix.execv exe_path [|exe_path|] with _ -> exit 127 )
  else (
    Unix.close write_fd;
    let buffer = Buffer.create 4096 in
    let bytes = Bytes.create 4096 in
    let rec read_all () =
      let n = Unix.read read_fd bytes 0 4096 in
      if n > 0 then (
        Buffer.add_subbytes buffer bytes 0 n;
        read_all () )
    in
    read_all ();
    Unix.close read_fd;
    let _, status = Unix.waitpid [] pid in
    let end_time = Unix.gettimeofday () in
    let passed =
      match status with
      | Unix.WEXITED 0 -> true
      | _ -> false
    in
    (passed, Buffer.contents buffer, end_time -. start_time) )

(** [build_batch targets] runs [dune build <targets>]: whether it exited
    with code 0, and what it printed on stderr.

    Note that dune keeps going past a failing target by default — the opposite
    behaviour is the opt-in [--stop-on-first-error].  That matters here: were
    the build to abandon everything at the first failure, a single broken test
    would be reported as a compilation failure for every target dune had not
    yet reached. *)
let build_batch targets =
  let log = Filename.temp_file "crane_test_build" ".log" in
  Fun.protect
    ~finally:(fun () -> try Sys.remove log with Sys_error _ -> ())
    (fun () ->
      let pid = Unix.fork () in
      if pid = 0 then (
        let dev_null = Unix.openfile "/dev/null" [Unix.O_WRONLY] 0 in
        let err = Unix.openfile log [Unix.O_WRONLY; Unix.O_TRUNC] 0o600 in
        Unix.dup2 dev_null Unix.stdout;
        Unix.dup2 err Unix.stderr;
        Unix.close dev_null;
        Unix.close err;
        try Unix.execvp "dune" (Array.of_list ("dune" :: "build" :: targets)) with _ -> exit 127 )
      else
        let _, status = Unix.waitpid [] pid in
        (status = Unix.WEXITED 0, In_channel.with_open_bin log In_channel.input_all))

let has_prefix prefix s = String.length s >= String.length prefix && String.sub s 0 (String.length prefix) = prefix

(** The test a line [File "tests/<category>/<name>/...", line ...] of dune's
    output names, if it is one. *)
let test_of_location line =
  if not (has_prefix "File \"" line) then None
  else
    match String.split_on_char '"' line with
    | _ :: path :: _ -> (
      match List.filter (fun d -> d <> ".") (String.split_on_char '/' path) with
      | "tests" :: category :: name :: _ :: _ -> Some {category; name}
      | _ -> None )
    | _ -> None

(** [reported_errors output]: the tests dune's [output] reports an error in,
    each with the report -- the lines from one [File ...] to the next, where
    one of them is an error.  A report of warnings alone is no failure. *)
let reported_errors output =
  let is_error line =
    has_prefix "Error" line
    || (let marker = "error:" in
        let n = String.length marker in
        let rec at i = i + n <= String.length line && (String.sub line i n = marker || at (i + 1)) in
        at 0)
  in
  let close current reports =
    match current with
    | Some (test, lines) when List.exists is_error lines -> (test, String.concat "\n" (List.rev lines)) :: reports
    | _ -> reports
  in
  let current, reports =
    List.fold_left
      (fun (current, reports) line ->
        if has_prefix "File \"" line then
          (Option.map (fun t -> (t, [line])) (test_of_location line), close current reports)
        else (Option.map (fun (t, lines) -> (t, line :: lines)) current, reports))
      (None, []) (String.split_on_char '\n' output)
  in
  List.rev (close current reports)

(** [build_all_tests tests] builds every test executable: the tests that
    failed, each with what dune said of it.  Every other test is then one
    of a [dune build] that succeeded, so its executable is what its sources
    make now.  A failure dune's output places in no test is found by
    building the halves of the list. *)
let rec build_all_tests tests =
  let target_of t = Printf.sprintf "tests/%s/%s/%s.t.exe" t.category t.name t.name in
  if tests = [] then []
  else
    let built, output = build_batch (List.map target_of tests) in
    if built then []
    else
      let reports = List.filter (fun (t, _) -> List.mem t tests) (reported_errors output) in
      let failed =
        List.fold_left (fun acc (t, report) -> if List.mem_assoc t acc then acc else (t, report) :: acc) [] reports
      in
      match (failed, tests) with
      | _ :: _, _ -> failed @ build_all_tests (List.filter (fun t -> not (List.mem_assoc t failed)) tests)
      | [], [t] -> [(t, output)]
      | [], _ ->
        let half = List.length tests / 2 in
        build_all_tests (List.filteri (fun i _ -> i < half) tests)
        @ build_all_tests (List.filteri (fun i _ -> i >= half) tests)

(** [run_test config test] executes a single already-compiled test binary
    from [_build/default/tests/<category>/<name>/]. *)
let run_test config test =
  let test_dir =
    Printf.sprintf
      "%s/_build/default/tests/%s/%s"
      config.project_root
      test.category
      test.name
  in
  let exe_name = Printf.sprintf "./%s.t.exe" test.name in
  let passed, output, duration = run_executable test_dir exe_name in
  {test; passed; output; duration}

(** [run_tests_batch config tests output_file] runs [tests] sequentially
    and serialises the results to [output_file] using {!Marshal}.
    Called inside each forked worker process. *)
let run_tests_batch config tests output_file =
  let results = List.map (run_test config) tests in
  let oc = open_out_bin output_file in
  Marshal.to_channel oc results [];
  close_out oc

(** [read_results_file file] deserialises the {!test_result} list
    written by {!run_tests_batch}. *)
let read_results_file file =
  let ic = open_in_bin file in
  let results : test_result list = Marshal.from_channel ic in
  close_in ic;
  results

(** {2 Timing cache} *)

(** Path to the timing cache file: [<root>/_build/.crane_test_times]. *)
let timing_cache_path root =
  Filename.concat root (Filename.concat "_build" ".crane_test_times")

(** [load_timing_cache root] reads the timing cache into a hash table
    mapping ["category/name"] to duration in seconds.  Returns an empty
    table if the file does not exist or cannot be parsed. *)
let load_timing_cache root =
  let path = timing_cache_path root in
  let tbl = Hashtbl.create 128 in
  ( try
      let ic = open_in path in
      ( try
          while true do
            let line = input_line ic in
            match String.index_opt line ' ' with
            | Some i ->
              let key = String.sub line 0 i in
              let dur = float_of_string (String.sub line (i + 1) (String.length line - i - 1)) in
              Hashtbl.replace tbl key dur
            | None -> ()
          done
        with End_of_file -> () );
      close_in ic
    with Sys_error _ -> () );
  tbl

(** [save_timing_cache root results all_tests] merges [results] into the
    existing cache and writes it back, pruning any entries whose key does
    not appear in [all_tests].  This prevents stale entries from
    accumulating when tests are renamed or deleted. *)
let save_timing_cache root results all_tests =
  let path = timing_cache_path root in
  let valid_keys = Hashtbl.create (List.length all_tests) in
  List.iter (fun t ->
    Hashtbl.replace valid_keys (t.category ^ "/" ^ t.name) true
  ) all_tests;
  let existing = load_timing_cache root in
  List.iter
    (fun (r : test_result) ->
      let key = r.test.category ^ "/" ^ r.test.name in
      Hashtbl.replace existing key r.duration)
    results;
  ( try
      let oc = open_out path in
      Hashtbl.iter (fun k v ->
        if Hashtbl.mem valid_keys k then
          Printf.fprintf oc "%s %.3f\n" k v
      ) existing;
      close_out oc
    with Sys_error _ -> () )

(** {2 Load-balanced partitioning} *)

(** [partition_greedy n tests timing_cache] distributes [tests] across
    [n] buckets using greedy longest-first scheduling.

    Tests are sorted by estimated duration (descending), then each test
    is assigned to the bucket with the smallest total load so far.
    Tests not found in [timing_cache] are assumed to take 0.1 s.

    This is a 2-approximation to optimal makespan scheduling (LPT rule)
    and works well in practice because a handful of tests (STM hash maps,
    deep trees) dominate the runtime while the remaining ~590 tests each
    take <100 ms. *)
let partition_greedy n lst timing_cache =
  let estimated t =
    let key = t.category ^ "/" ^ t.name in
    match Hashtbl.find_opt timing_cache key with
    | Some d -> d
    | None -> 0.1
  in
  let sorted = List.sort (fun a b ->
    compare (estimated b) (estimated a)) lst in
  let loads = Array.make n 0.0 in
  let buckets = Array.make n [] in
  List.iter (fun t ->
    let min_i = ref 0 in
    for i = 1 to n - 1 do
      if loads.(i) < loads.(!min_i) then min_i := i
    done;
    buckets.(!min_i) <- t :: buckets.(!min_i);
    loads.(!min_i) <- loads.(!min_i) +. estimated t
  ) sorted;
  Array.map List.rev buckets

(** {2 Top-level entry point} *)

(** [run_tests_parallel config tests] builds and runs all [tests],
    returning a list of {!test_result} sorted by {!compare_test_id}.

    Phase 1 compiles every test ({!build_all_tests}).  Phase 2
    distributes runnable executables across [config.jobs] forked workers
    using {!partition_greedy} for load balancing.  Each worker writes its
    results to a temp file; the parent collects and merges them.

    Tests that fail to extract or to compile are included in the results
    with [passed = false], [output] what dune said. *)
let run_tests_parallel config tests =
  if tests = [] then
    []
  else
    let compile_failures = build_all_tests tests in
    let compile_fail_set = Hashtbl.create 16 in
    List.iter
      (fun (t, _) -> Hashtbl.replace compile_fail_set (t.category ^ "/" ^ t.name) true)
      compile_failures;
    let runnable =
      List.filter
        (fun t -> not (Hashtbl.mem compile_fail_set (t.category ^ "/" ^ t.name)))
        tests
    in
    let compile_fail_results =
      List.map
        (fun (t, report) ->
          { test = t;
            passed = false;
            output = "Build failed\n" ^ report;
            duration = 0.0
          })
        compile_failures
    in

    (* Phase 2: Run test executables in parallel *)
    let num_workers = min config.jobs (List.length runnable) in
    let batches = partition_greedy num_workers runnable (load_timing_cache config.project_root) in
    let tmpdir = try Sys.getenv "TMPDIR" with Not_found -> "/tmp" in

    let workers =
      Array.mapi
        (fun i batch ->
          if batch = [] then
            None
          else
            let output_file =
              Printf.sprintf "%s/crane_test_%d_%d" tmpdir (Unix.getpid ()) i
            in
            let pid = Unix.fork () in
            if pid = 0 then (
              run_tests_batch config batch output_file;
              exit 0 )
            else
              Some (pid, output_file) )
        batches
    in

    let all_results =
      Array.fold_left
        (fun acc worker ->
          match worker with
          | None -> acc
          | Some (pid, output_file) ->
            let _, status = Unix.waitpid [] pid in
            let results =
              if status = Unix.WEXITED 0 && Sys.file_exists output_file then (
                let r = read_results_file output_file in
                Sys.remove output_file;
                r )
              else
                []
            in
            results @ acc )
        []
        workers
    in

    List.sort (fun a b -> compare_test_id a.test b.test)
      (compile_fail_results @ all_results)
