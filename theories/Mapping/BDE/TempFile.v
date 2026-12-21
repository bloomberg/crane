(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Temporary file effects for the BDE flavor.

   Re-exports shared definitions from [Effect/TempFile.v] and adds C++
   extraction mappings targeting BDE ([bsl::]).

   Safety:
   - The caller-supplied prefix is reduced to a single filename component
     (everything after the last ['/']) so directory separators, [..], or an
     absolute path cannot escape the system temporary directory (CWE-22).
   - Entries are created with an unpredictable name and O_EXCL / mkdir, which
     fail atomically if the path already exists (so a pre-created file or
     symlink is never followed), and with owner-only permissions.
   - A temporary *file* is created inside a fresh owner-only (0700) directory.
     Because no other user can traverse that directory, the returned path
     cannot be swapped or symlink-raced by a local attacker before the caller
     reopens it -- the effect returns a path rather than the secure descriptor,
     so this containment is what keeps later opens safe (CWE-367 / CWE-377).
   - Failures are reported by exception rather than returning an invalid path,
     or as [None] by the operations whose names start with [try_].
*)
From Crane Require Extraction.
From Crane Require Import Mapping.BDE.
From Crane Require Export Effect.TempFile.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp TempFileCpp.
Local Open Scope pstring_scope.

(** A new directory of a random name under the system's temporary one,
    which only its owner can enter: [target] is assigned its path.  Its name
    starts with the last component of [prefix], the local [name]. *)
Definition make_directory (prefix : Term) (target : PrimString.string) : list Stmt :=
  let number := Call "bsl::to_string" [] [Invoke (Var "random") []] in
  let fresh := Binop (Add Unchecked) (Binop (Add Unchecked) (Binop (Add Unchecked) (Binop (Add Unchecked) (Var "base") (StringLit "/")) (Var "name")) number) number in
  [Declare "name" (Name "bsl::string") [prefix];
   Bind "slash" (Method (Var "name") "find_last_of" [Verbatim "'/'"]);
   If (Binop NotEqual (Var "slash") (Verbatim "bsl::string::npos"))
     [Assign (Var "name") (Method (Var "name") "substr" [Binop (Add Unchecked) (Var "slash") (lit 1)])] [];
   If (Binop Or (Method (Var "name") "empty" [])
         (Binop Or (Binop Equal (Var "name") (StringLit ".")) (Binop Equal (Var "name") (StringLit ".."))))
     [Assign (Var "name") (StringLit "tmp")] [];
   Declare "base" (Name "bsl::string") [];
   Do (Call "bdls::FilesystemUtil::getSystemTemporaryDirectory" [] [Unop AddressOf (Var "base")]);
   Declare "random" (Name "std::random_device") [];
   Bind "made" (BoolLit false);
   While (Unop Not (Var "made"))
     [Assign (Var target) fresh;
      Assign (Var "made") (Binop Equal (Call "::mkdir" [] [Method (Var target) "c_str" []; Verbatim "0700"]) (lit 0));
      If (Binop And (Unop Not (Var "made")) (Binop NotEqual (Verbatim "errno") (Verbatim "EEXIST")))
        [Throw (Name "std::runtime_error") [StringLit "crane: failed to create temporary directory"]] []]].

(** [create_temp_dir]: such a directory. *)
Definition create_temp_dir_body (prefix : Term) : list Stmt :=
  [Declare "dir" ResultType [];
   Block (make_directory prefix "dir");
   Return (Var "dir")].

(** [create_temp_file]: a new file in such a directory, created with
    [O_EXCL]. *)
Definition create_temp_file_body (prefix : Term) : list Stmt :=
  [Declare "file" ResultType [];
   Block
     (Declare "dir" (Name "bsl::string") []
      :: make_directory prefix "dir"
      ++ [Assign (Var "file") (Binop (Add Unchecked) (Binop (Add Unchecked) (Var "dir") (StringLit "/")) (Var "name"));
          Init "fd" (Name "int")
            (Call "::open" [] [Method (Var "file") "c_str" []; Verbatim "O_CREAT | O_EXCL | O_RDWR"; Verbatim "0600"]);
          If (Binop Less (Var "fd") (lit 0))
            [Throw (Name "std::runtime_error") [StringLit "crane: failed to create temporary file"]] [];
          Do (Call "::close" [] [Var "fd"])]);
   Return (Var "file")].

(** As in [Mapping/Std/TempFile.v], but rooted at
    [bdls::FilesystemUtil::getSystemTemporaryDirectory] with [bsl::string]
    paths. *)
#[export] Instance tempFileE_mapping (T : Type) : TypeMapping (tempFileE T) :=
  event_family ["bdls_filesystemutil.h"; "bsl_string.h"; "random"; "fcntl.h"; "sys/stat.h"; "unistd.h"; "cerrno"; "stdexcept"; "system_error"]
    [event_statements (Ref (@CreateTempFile)) (create_temp_file_body (Arg "0"));
     event_statements (Ref (@CreateTempDir)) (create_temp_dir_body (Arg "0"));
     event_statements (Ref (@TryCreateTempFile)) (try_create_temp_file_body (Arg "0"));
     event_statements (Ref (@TryCreateTempDir)) (try_create_temp_dir_body (Arg "0"))].

(** [create_temp_file]: [mkdir] a fresh 0700 directory,
    then [open] the file in it with [O_EXCL]. *)
#[export] Instance create_temp_file_mapping : OperationMapping (Ref (@create_temp_file)) :=
  effect_cpp ["bdls_filesystemutil.h"; "bsl_string.h"; "random"; "fcntl.h"; "sys/stat.h"; "unistd.h"; "cerrno"; "stdexcept"] ["prefix"]
    (Statements (create_temp_file_body (Arg "prefix"))).

(** [create_temp_dir]: [mkdir] a fresh 0700
    directory, retrying on name collision. *)
#[export] Instance create_temp_dir_mapping : OperationMapping (Ref (@create_temp_dir)) :=
  effect_cpp ["bdls_filesystemutil.h"; "bsl_string.h"; "random"; "sys/stat.h"; "cerrno"; "stdexcept"] ["prefix"]
    (Statements (create_temp_dir_body (Arg "prefix"))).

(** [try_create_temp_file] is [try_create_temp_file_body]. *)
#[export] Instance try_create_temp_file_mapping : OperationMapping (Ref (@try_create_temp_file)) :=
  effect_cpp try_headers ["prefix"] (Statements (try_create_temp_file_body (Arg "prefix"))).

(** [try_create_temp_dir] is [try_create_temp_dir_body]. *)
#[export] Instance try_create_temp_dir_mapping : OperationMapping (Ref (@try_create_temp_dir)) :=
  effect_cpp try_headers ["prefix"] (Statements (try_create_temp_dir_body (Arg "prefix"))).
