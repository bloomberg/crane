(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Shell-free subprocess execution and argument handling.

    All child processes receive explicit argv arrays. Temporary files are used
    only to capture streams for callers that need complete output. *)

(** Captured termination status, stdout, and stderr from one child process. *)
type captured_output = {
  status : Unix.process_status;  (** Status returned by [waitpid]. *)
  stdout : string;  (** Complete standard-output stream. *)
  stderr : string;  (** Complete standard-error stream. *)
}

(** Malformed quoted or escaped input supplied to {!split_arguments}. *)
exception Invalid_arguments of string

(** [read_file filename] returns the complete binary contents of [filename] and
    closes the input channel on both success and failure. *)
let read_file filename =
  let ic = open_in_bin filename in
  Fun.protect
    ~finally:(fun () -> close_in_noerr ic)
    (fun () -> really_input_string ic (in_channel_length ic))

(** Remove [filename] when it exists; otherwise do nothing. *)
let remove_if_exists filename =
  if Sys.file_exists filename then Sys.remove filename

(** Test whether [filename] identifies an executable non-directory entry. *)
let executable_file filename =
  try
    Unix.access filename [Unix.X_OK];
    not (Sys.is_directory filename)
  with Unix.Unix_error _ -> false

(** Locate an executable either at its explicit path or by searching [PATH]. *)
let executable_available executable =
  if String.contains executable Filename.dir_sep.[0] then
    executable_file executable
  else
    match Sys.getenv_opt "PATH" with
    | None -> false
    | Some path ->
      String.split_on_char ':' path
      |> List.exists (fun directory ->
           executable_file (Filename.concat directory executable) )

(** Execute a program directly, with optional file redirection, and wait for
    its termination. Open redirection descriptors are always closed. *)
let run ?stdin_file ?stdout_file ?stderr_file program args =
  let open_output filename =
    Unix.openfile
      filename
      [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC]
      0o600
  in
  let stdin_fd =
    Option.map (fun filename -> Unix.openfile filename [Unix.O_RDONLY] 0) stdin_file
  in
  let stdout_fd = Option.map open_output stdout_file in
  let stderr_fd = Option.map open_output stderr_file in
  let close_redirects () =
    Option.iter Unix.close stdin_fd;
    Option.iter Unix.close stdout_fd;
    Option.iter Unix.close stderr_fd
  in
  Fun.protect
    ~finally:close_redirects
    (fun () ->
      let stdin_fd = match stdin_fd with Some fd -> fd | None -> Unix.stdin in
      let stdout_fd = match stdout_fd with Some fd -> fd | None -> Unix.stdout in
      let stderr_fd = match stderr_fd with Some fd -> fd | None -> Unix.stderr in
      let argv = Array.of_list (program :: args) in
      CUnix.waitpid_non_intr (Unix.create_process program argv stdin_fd stdout_fd stderr_fd) )

(** Execute a program while capturing stdout and stderr in separate temporary
    files. The temporary files are deleted after their contents are read. *)
let capture program args =
  let stdout_file = Filename.temp_file "crane_process_stdout" ".log" in
  let stderr_file = Filename.temp_file "crane_process_stderr" ".log" in
  Fun.protect
    ~finally:(fun () ->
      remove_if_exists stdout_file;
      remove_if_exists stderr_file )
    (fun () ->
      let status = run ~stdout_file ~stderr_file program args in
      {
        status;
        stdout = read_file stdout_file;
        stderr = read_file stderr_file;
      } )

(* How often a pool looks for a child that has ended, or a slot that has
   come free, in seconds. *)
let poll_interval = 0.01

let run_pool ~slot commands =
  let commands = Array.of_list commands in
  let count = Array.length commands in
  let statuses = Array.make count None in
  let failed = ref false in
  (* One child at a time needs no slot, so a pool always advances. *)
  let own_free = ref true in
  let admit () =
    if !own_free then begin
      own_free := false;
      Some (fun () -> own_free := true)
    end
    else slot ()
  in
  let start i release =
    let program, args, stderr_file = commands.(i) in
    try
      let stderr_fd =
        Unix.openfile stderr_file [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC; Unix.O_CLOEXEC] 0o600
      in
      Fun.protect
        ~finally:(fun () -> Unix.close stderr_fd)
        (fun () ->
          let argv = Array.of_list (program :: args) in
          (Unix.create_process program argv Unix.stdin Unix.stdout stderr_fd, i, release) )
    with e ->
      release ();
      raise e
  in
  let running = ref [] and next = ref 0 in
  let rec fill () =
    if !next < count && not !failed then
      match admit () with
      | None -> ()
      | Some release ->
        running := start !next release :: !running;
        incr next;
        fill ()
  in
  (* Whether the child has ended; its slot is released if so. *)
  let ended (pid, i, release) =
    match Unix.waitpid [Unix.WNOHANG] pid with
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> false
    | 0, _ -> false
    | _, status ->
      statuses.(i) <- Some status;
      if status <> Unix.WEXITED 0 then failed := true;
      release ();
      true
  in
  let stop (pid, _, release) =
    (try Unix.kill pid Sys.sigterm with Unix.Unix_error _ -> ());
    (try ignore (CUnix.waitpid_non_intr pid) with Unix.Unix_error _ -> ());
    release ()
  in
  let rec loop () =
    fill ();
    if !running <> [] then begin
      let before = List.length !running in
      (* One at a time, so that an exception leaves [running] to be the
         children not yet waited for. *)
      List.iter
        (fun child -> if ended child then running := List.filter (fun c -> c != child) !running)
        !running;
      if List.length !running = before then
        (try Unix.sleepf poll_interval with Unix.Unix_error (Unix.EINTR, _, _) -> ());
      loop ()
    end
  in
  Fun.protect ~finally:(fun () -> List.iter stop !running) loop;
  Array.to_list statuses

(** Convert Unix termination states to conventional integer exit codes. *)
let exit_code = function
  | Unix.WEXITED n -> n
  | Unix.WSIGNALED n -> 128 + n
  | Unix.WSTOPPED n -> 128 + n

(** Tokenize shell-like argument text without executing or expanding it.

    The parser implements quoting and escaping only: it deliberately performs
    no variable, wildcard, command, or tilde expansion. *)
let split_arguments arguments =
  let args = ref [] in
  let token = Buffer.create (String.length arguments) in
  let token_started = ref false in
  let push_token () =
    if !token_started then (
      args := Buffer.contents token :: !args;
      Buffer.clear token;
      token_started := false )
  in
  let add_char c =
    token_started := true;
    Buffer.add_char token c
  in
  let invalid message = raise (Invalid_arguments message) in
  let rec loop i quote =
    if i = String.length arguments then
      match quote with
      | Some _ -> invalid "unterminated quoted argument"
      | None -> push_token ()
    else
      let c = arguments.[i] in
      match (quote, c) with
      | None, (' ' | '\t' | '\n' | '\r') ->
        push_token ();
        loop (i + 1) None
      | None, ('\'' | '"' as q) ->
        token_started := true;
        loop (i + 1) (Some q)
      | Some q, c when Char.equal q c -> loop (i + 1) None
      | (None | Some '"'), '\\' ->
        if i + 1 = String.length arguments then
          invalid "trailing backslash"
        else (
          add_char arguments.[i + 1];
          loop (i + 2) quote )
      | _, c ->
        add_char c;
        loop (i + 1) quote
  in
  loop 0 None;
  List.rev !args
