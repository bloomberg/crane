(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Shared directory effect definitions (flavor-independent).

   Contains the effect inductive ([dirE]) and smart constructors that are
   identical across library flavors. Flavor files ([Mapping/Std/Dir.v], [Mapping/BDE/Dir.v])
   re-export this module and add flavor-specific C++ extraction mappings.
*)
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Crane Require Import Monad.ITree.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Stdlib Require List.

(**
   Security note (CWE-22 / CWE-73).

   [dirE] grants raw host filesystem authority: the path argument of
   [CreateDirectory], [RemoveDirectory], and [ListDirectory] is passed to the
   underlying C++ filesystem call verbatim, so an absolute path or a [..]
   traversal reaches whatever the generated process can access. In particular
   [RemoveDirectory] maps to a *recursive* delete, so an attacker-influenced
   path can remove an arbitrary directory tree. This is intentional -- these
   are general-purpose directory effects with no single containment root, so
   path confinement is a policy only the *embedding application* can define.

   A program that exposes these effects to untrusted input MUST confine the
   path before calling the effect (canonicalize and check containment under an
   approved root, reject absolute paths and [..] where unsafe) and should treat
   [RemoveDirectory] as an opt-in destructive operation. The mappings
   themselves only guarantee that a failed or malformed path degrades to a
   neutral result rather than crashing the process, and that [ListDirectory]
   caps the number of entries it materializes (see [Mapping/Std/Dir.v]); they do NOT
   restrict which paths are reachable.
*)
Inductive dirE : Type -> Type :=
(** Create a directory and any missing parents; [true] on success. *)
| CreateDirectory : string -> dirE bool
(** Remove a directory tree recursively; [true] on success. *)
| RemoveDirectory : string -> dirE bool
(** The entry names (not full paths) of a directory, in no particular order. *)
| ListDirectory : string -> dirE (list string)
(** The process's working directory. *)
| CurrentPath : dirE string
(** The same two, or [None] if they cannot be told. *)
| TryListDirectory : string -> dirE (option (list string))
| TryCurrentPath : dirE (option string).

(** Create [path] with its missing parents. *)
Definition create_directory {E} `{dirE -< E} (path : string) : itree E bool :=
  embed (CreateDirectory path).
(** Recursively delete [path]; see the security note on [dirE]. *)
Definition remove_directory {E} `{dirE -< E} (path : string) : itree E bool :=
  embed (RemoveDirectory path).
(** The entry names of the directory [path], at most 65536 of them; none if it
    cannot be read. *)
Definition list_directory {E} `{dirE -< E} (path : string) : itree E (list string) :=
  embed (ListDirectory path).
(** The working directory, or the empty string if it cannot be told. *)
Definition current_path {E} `{dirE -< E} : itree E string :=
  embed CurrentPath.
(** The entry names of the directory [path], or [None] if they cannot all be
    read: there is no such directory, or it has more than 65536. *)
Definition try_list_directory {E} `{dirE -< E} (path : string) : itree E (option (list string)) :=
  embed (TryListDirectory path).
(** The working directory, or [None] if it cannot be told, as when it has been
    removed. *)
Definition try_current_path {E} `{dirE -< E} : itree E (option string) :=
  embed TryCurrentPath.

(** * The C++

    The statements that read a directory, [ns] being the namespace of the
    library's strings, [std] or [bsl]. *)
Module DirCpp.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Section Bodies.
Variable ns : string.

(** The type of a list of names. *)
Definition names_type : string := cat "List<" (cat ns "::string>").

(** Put before [entries] the names in the directory [path], at most 65536, the
    last read first, and then do [after].  [entry] is at the end unless there
    are more, and [ec] tells of an error. *)
Definition read_entries (path : Term) (after : list Stmt) : list Stmt :=
  let iterator := Name "std::filesystem::directory_iterator" in
  [Declare "ec" (Name "std::error_code") [];
   Init "count" (Int Size) (lit 0);
   Declare "entry" iterator [path; Var "ec"];
   While (Binop And (Binop And (Unop Not (Var "ec")) (Binop NotEqual (Var "entry") (Build iterator [])))
            (Binop Less (Var "count") (lit 65536)))
     [Assign (Var "entries")
        (Call (cat names_type "::cons") []
           [Method (Method (Method (Unop Deref (Var "entry")) "path" []) "filename" []) "string" [];
            Call "std::move" [] [Var "entries"]]);
      Do (Method (Var "entry") "increment" [Var "ec"]);
      Assign (Var "count") (Binop (Add Unchecked) (Var "count") (lit 1))]]
  ++ after.

(** [list_directory]: what was read before an error.  The directory is closed
    before the statements after it run. *)
Definition list_directory_body (path : Term) : list Stmt :=
  [Init "entries" ResultType (Call (cat names_type "::nil") [] []);
   Block (read_entries path []);
   Return (Var "entries")].

(** [try_list_directory]: nothing, if not all were read. *)
Definition try_list_directory_body (path : Term) : list Stmt :=
  [Bind "entries" (Call (cat names_type "::nil") [] []);
   Init "whole" Bool (BoolLit false);
   Block
     (read_entries path
        [Assign (Var "whole")
           (Binop And (Unop Not (Var "ec"))
              (Binop Equal (Var "entry") (Build (Name "std::filesystem::directory_iterator") [])))]);
   some_if (Var "whole") (Call "std::move" [] [Var "entries"])].

End Bodies.

(** [std::filesystem] in both flavours. *)
Definition try_current_path_body : list Stmt :=
  [Declare "ec" (Name "std::error_code") [];
   Bind "dir" (Call "std::filesystem::current_path" [] [Var "ec"]);
   some_if (Unop Not (Var "ec")) (Method (Var "dir") "string" [])].

End DirCpp.
