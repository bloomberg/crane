(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Shared filesystem path effect definitions (flavor-independent).

   Contains the effect inductive ([pathE]) and smart constructors that are
   identical across library flavors. Flavor files ([Mapping/Std/Path.v], [Mapping/BDE/Path.v])
   re-export this module and add flavor-specific C++ extraction mappings.

   For checking path existence, use [file_exists] from [fileE] (in [Effect/IO.v]).
*)
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Crane Require Import Monad.ITree.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Stdlib Require List.

(** Filesystem path queries: normalization and file-type tests. *)
Inductive pathE : Type -> Type :=
(** The absolute path with symlinks, [.] and [..] resolved; the path must exist. *)
| Canonical : string -> pathE string
(** The path relative to the working directory. *)
| Relative : string -> pathE string
(** The path made absolute against the working
    directory, without touching the filesystem. *)
| Absolute : string -> pathE string
(** Whether the path names a directory. *)
| IsDirectory : string -> pathE bool
(** Whether the path names a regular file. *)
| IsRegularFile : string -> pathE bool
(** The first three, or [None] where there is no such path. *)
| TryCanonical : string -> pathE (option string)
| TryRelative : string -> pathE (option string)
| TryAbsolute : string -> pathE (option string).

(** Resolve [path] to its canonical absolute form; this and the next two answer
    with the empty string if they cannot. *)
Definition canonical {E} `{pathE -< E} (path : string) : itree E string :=
  embed (Canonical path).
(** [path] relative to the working directory. *)
Definition relative {E} `{pathE -< E} (path : string) : itree E string :=
  embed (Relative path).
(** [path] made absolute. *)
Definition absolute {E} `{pathE -< E} (path : string) : itree E string :=
  embed (Absolute path).
(** Whether [path] is a directory. *)
Definition is_directory {E} `{pathE -< E} (path : string) : itree E bool :=
  embed (IsDirectory path).
(** Whether [path] is a regular file. *)
Definition is_regular_file {E} `{pathE -< E} (path : string) : itree E bool :=
  embed (IsRegularFile path).
(** Resolve [path] to its canonical absolute form, or [None] if nothing is
    there or it cannot be told. *)
Definition try_canonical {E} `{pathE -< E} (path : string) : itree E (option string) :=
  embed (TryCanonical path).
(** [path] relative to the working directory, or [None] if it cannot be
    told. *)
Definition try_relative {E} `{pathE -< E} (path : string) : itree E (option string) :=
  embed (TryRelative path).
(** [path] made absolute, or [None] if it cannot be. *)
Definition try_absolute {E} `{pathE -< E} (path : string) : itree E (option string) :=
  embed (TryAbsolute path).

(** * The C++ *)
Module PathCpp.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** The path [f] of [std::filesystem] makes of [path], unless it reports an
    error. *)
Definition try_path (f : string) (path : Term) : list Stmt :=
  [Declare "ec" (Name "std::error_code") [];
   Bind "resolved" (Call f [] [path; Var "ec"]);
   some_if (Unop Not (Var "ec")) (Method (Var "resolved") "string" [])].

(** [resolved], [path] relative to the working directory, then [answer]; [ec]
    tells of an error.  The path is made absolute first: libstdc++'s
    [weakly_canonical] keeps a relative path none of whose leading names
    exists relative, which [std::filesystem::relative] then cannot relate to
    the absolute working directory and answers with the empty path. *)
Definition relative_then (path : Term) (answer : list Stmt) : list Stmt :=
  List.app
  [Declare "ec" (Name "std::error_code") [];
   Bind "whole" (Call "std::filesystem::absolute" [] [path; Var "ec"]);
   Bind "resolved"
     (Cond (Var "ec") (Build (Name "std::filesystem::path") [])
        (Call "std::filesystem::relative" [] [Var "whole"; Var "ec"]))]
  answer.
(** [try_relative]: none on error. *)
Definition try_relative_body (path : Term) : list Stmt :=
  relative_then path [some_if (Unop Not (Var "ec")) (Method (Var "resolved") "string" [])].

End PathCpp.
