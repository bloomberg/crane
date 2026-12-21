(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Shared temporary file effect definitions (flavor-independent).

   Contains the effect inductive ([tempFileE]) and smart constructors that
   are identical across library flavors. Flavor files ([Mapping/Std/TempFile.v],
   [Mapping/BDE/TempFile.v]) re-export this module and add flavor-specific C++
   extraction mappings.
*)
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Crane Require Import Monad.ITree.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Stdlib Require List.

(** Fresh entries in the system temporary
    directory, named after a caller prefix. *)
Inductive tempFileE : Type -> Type :=
(** Create an empty temporary file and return its path. *)
| CreateTempFile : string -> tempFileE string
(** Create an empty temporary directory and return its path. *)
| CreateTempDir : string -> tempFileE string
(** The same two, or [None] if they cannot be created. *)
| TryCreateTempFile : string -> tempFileE (option string)
| TryCreateTempDir : string -> tempFileE (option string).

(** A new empty file whose name starts with [prefix].  If it cannot be created,
    as where the system has no directory for it, the program ends with a C++
    exception. *)
Definition create_temp_file {E} `{tempFileE -< E} (prefix : string)
  : itree E string := embed (CreateTempFile prefix).
(** A new empty directory whose name starts with [prefix], or an exception as
    well. *)
Definition create_temp_dir {E} `{tempFileE -< E} (prefix : string)
  : itree E string := embed (CreateTempDir prefix).
(** A new empty file whose name starts with [prefix], or [None] if it cannot be
    created. *)
Definition try_create_temp_file {E} `{tempFileE -< E} (prefix : string)
  : itree E (option string) := embed (TryCreateTempFile prefix).
(** A new empty directory whose name starts with [prefix], or [None] if it
    cannot be created. *)
Definition try_create_temp_dir {E} `{tempFileE -< E} (prefix : string)
  : itree E (option string) := embed (TryCreateTempDir prefix).

(** * The C++

    As that of the flavor files, by [std::filesystem] in both flavours, and
    without exceptions. *)
Module TempFileCpp.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** Try random names in the system's temporary directory until a new directory
    is [made], which only its owner can enter, or that has [failed].  [dir] is
    its path, and starts with the last component of [prefix], the local
    [name]. *)
Definition try_make_directory (prefix : Term) : list Stmt :=
  let number := Call "std::to_string" [] [Invoke (Var "random") []] in
  let fresh := Method (Binop Div (Var "base") (Binop (Add Unchecked) (Binop (Add Unchecked) (Var "name") number) number)) "string" [] in
  [Init "name" (Name "std::string")
     (Method (Method (Build (Name "std::filesystem::path") [prefix]) "filename" []) "string" []);
   If (Binop Or (Method (Var "name") "empty" [])
         (Binop Or (Binop Equal (Var "name") (StringLit ".")) (Binop Equal (Var "name") (StringLit ".."))))
     [Assign (Var "name") (StringLit "tmp")] [];
   Declare "ec" (Name "std::error_code") [];
   Bind "base" (Call "std::filesystem::temp_directory_path" [] [Var "ec"]);
   Init "failed" Bool (Binop NotEqual (Method (Var "ec") "value" []) (lit 0));
   Declare "random" (Name "std::random_device") [];
   Declare "dir" (Name "std::string") [];
   Init "made" Bool (BoolLit false);
   While (Binop And (Unop Not (Var "made")) (Unop Not (Var "failed")))
     [Assign (Var "dir") fresh;
      Assign (Var "made") (Binop Equal (Call "::mkdir" [] [Method (Var "dir") "c_str" []; Verbatim "0700"]) (lit 0));
      Assign (Var "failed") (Binop And (Unop Not (Var "made")) (Binop NotEqual (Verbatim "errno") (Verbatim "EEXIST")))]].

Definition try_create_temp_dir_body (prefix : Term) : list Stmt :=
  try_make_directory prefix ++ [some_if (Var "made") (Var "dir")].

(** The directory goes again if there can be no file in it. *)
Definition try_create_temp_file_body (prefix : Term) : list Stmt :=
  try_make_directory prefix
  ++ [Init "file" (Name "std::string")
        (Binop (Add Unchecked) (Binop (Add Unchecked) (Var "dir") (StringLit "/")) (Var "name"));
      If (Var "made")
        [Init "fd" (Name "int")
           (Call "::open" [] [Method (Var "file") "c_str" []; Verbatim "O_CREAT | O_EXCL | O_RDWR"; Verbatim "0600"]);
         Assign (Var "made") (Binop GreaterEq (Var "fd") (lit 0));
         If (Var "made") [Do (Call "::close" [] [Var "fd"])] [Do (Call "::rmdir" [] [Method (Var "dir") "c_str" []])]] [];
      some_if (Var "made") (Var "file")].

(** Their headers. *)
Definition try_headers : list string :=
  ["filesystem"; "random"; "string"; "system_error"; "fcntl.h"; "sys/stat.h"; "unistd.h"; "cerrno"].

End TempFileCpp.
