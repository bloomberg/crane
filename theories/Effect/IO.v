(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Shared IO effect definitions (flavor-independent).

   Contains the effect inductives ([consoleE], [fileE]), composed effect
   ([ioE]), and smart constructors that are identical across library flavors.
   Flavor files ([Mapping/Std/IO.v], [Mapping/BDE/IO.v]) re-export this module and add
   flavor-specific C++ extraction mappings.

   Each operation that can fail and does not say so has one that does, of the
   same name after [try_], here as in the other effects: [try_read] answers
   [None] where [read] answers with the empty string.
*)
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Crane Require Import Monad.ITree.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Stdlib Require List.

(** Console IO on standard input and output. *)
Inductive consoleE : Type -> Type :=
(** Write a string with no newline. *)
| Print : string -> consoleE unit
(** Write a string and a newline. *)
| PrintEndline : string -> consoleE unit
(** Read one line, without its newline. *)
| GetLine : consoleE string
(** The same, or [None] at the end of the input. *)
| TryGetLine : consoleE (option string).

(**
   Security note (CWE-22 / CWE-73).

   [fileE] grants raw host filesystem authority: the path argument of
   [ReadFile], [WriteFile], [AppendFile], [FileExists], and [RemoveFile] is
   passed through to the underlying C++ filesystem call verbatim, so an
   absolute path or a [..] traversal reaches whatever the generated process
   can access. This is intentional -- these are general-purpose filesystem
   effects with no single containment root, so path confinement is a policy
   only the *embedding application* can define.

   A program that exposes these effects to untrusted input MUST confine the
   path before calling the effect (canonicalize and check containment under an
   approved root, reject absolute paths and [..] where unsafe, and gate
   destructive operations). The mappings themselves only guarantee that a
   failed or malformed path degrades to a neutral result rather than crashing
   the process (see [Mapping/Std/IO.v]); they do NOT restrict which paths are reachable.
   For containment guarantees, use [tempFileE] (see [Effect/TempFile.v]), whose
   mappings reduce the caller prefix to a single filename component under the
   system temporary directory.
*)
Inductive fileE : Type -> Type :=
(** The whole contents of a file. *)
| ReadFile : string -> fileE string
(** Replace a file's contents, creating it if needed. *)
| WriteFile : string -> string -> fileE unit
(** Append to a file, creating it if needed. *)
| AppendFile : string -> string -> fileE unit
(** Whether anything exists at the path. *)
| FileExists : string -> fileE bool
(** Delete the file at the path. *)
| RemoveFile : string -> fileE unit
(** The same four, saying whether they could. *)
| TryReadFile : string -> fileE (option string)
| TryWriteFile : string -> string -> fileE bool
| TryAppendFile : string -> string -> fileE bool
| TryRemoveFile : string -> fileE bool.

(** The usual IO events: console plus files.
    Only a Rocq abbreviation, never emitted. *)
Definition ioE := consoleE +' fileE.
Crane Extract Skip ioE.

(** Write [s] to standard output. *)
Definition print {E} `{consoleE -< E} (s : string) : itree E unit := embed (Print s).
(** Write [s] and a newline to standard output. *)
Definition print_endline {E} `{consoleE -< E} (s : string) : itree E unit := embed (PrintEndline s).
(** Read a line from standard input; an empty one at its end. *)
Definition get_line {E} `{consoleE -< E} : itree E string := embed GetLine.
(** Read a line from standard input, or [None] at its end.  What is after the
    last newline is a line, unless it is empty. *)
Definition try_get_line {E} `{consoleE -< E} : itree E (option string) := embed TryGetLine.

(** The contents of the file at [path], or the empty string if it cannot be
    read. *)
Definition read {E} `{fileE -< E} (path : string) : itree E string := embed (ReadFile path).
(** Overwrite the file at [path] with [content]. *)
Definition write_file {E} `{fileE -< E} (path content : string) : itree E unit := embed (WriteFile path content).
(** Append [content] to the file at [path]. *)
Definition append_file {E} `{fileE -< E} (path content : string) : itree E unit := embed (AppendFile path content).
(** Whether [path] exists. *)
Definition file_exists {E} `{fileE -< E} (path : string) : itree E bool := embed (FileExists path).
(** Delete the file at [path]. *)
Definition remove_file {E} `{fileE -< E} (path : string) : itree E unit := embed (RemoveFile path).

(** The contents of the file at [path], or [None] if it cannot be read: there
    is none, it is a folder, or it has more bytes than a [string] holds
    ([PrimString.max_length]). *)
Definition try_read {E} `{fileE -< E} (path : string) : itree E (option string) := embed (TryReadFile path).
(** Overwrite the file at [path] with [content].  [false] if that could not
    all be written; the file may have lost what it had. *)
Definition try_write_file {E} `{fileE -< E} (path content : string) : itree E bool := embed (TryWriteFile path content).
(** Append [content] to the file at [path].  [false] if that could not all be
    written; the file may have got some of it. *)
Definition try_append_file {E} `{fileE -< E} (path content : string) : itree E bool := embed (TryAppendFile path content).
(** Delete the file, or the empty folder, at [path].  [false] if it could not
    be, or there is none. *)
Definition try_remove_file {E} `{fileE -< E} (path : string) : itree E bool := embed (TryRemoveFile path).

(** * The C++

    The statements performing those that say whether they could, [ns] being
    the namespace of the library, [std] or [bsl]. *)
Module IOCpp.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Section Bodies.
Variable ns : string.

(** The name [x] of the library. *)
Definition lib (x : string) : string := cat ns (cat "::" x).

Definition try_get_line_body : list Stmt :=
  [Declare "line" (Name (lib "string")) [];
   some_if (Call (lib "getline") [] [Verbatim (lib "cin"); Var "line"]) (Call "std::move" [] [Var "line"])].

(** The file is read a block at a time, up to more than a [string] holds.  A
    folder opens as a file on some systems, and has no bytes. *)
Definition try_read_body (path : Term) : list Stmt :=
  [Declare "contents" (Name (lib "string")) [];
   Init "whole" Bool (BoolLit false);
   Block
     [Declare "ec" (Name "std::error_code") [];
      Declare "file" (Name (lib "ifstream")) [path; Verbatim (lib "ios::binary")];
      If (Binop And (Var "file") (Unop Not (Call "std::filesystem::is_directory" [] [path; Var "ec"])))
        [While (Binop And (Var "file") (Binop LessEq (Method (Var "contents") "size" []) (lit 16777211)))
           [Init "size" (Int Size) (Method (Var "contents") "size" []);
            Do (Method (Var "contents") "resize" [Binop (Add Unchecked) (Var "size") (lit 65536)]);
            Do (Method (Var "file") "read" [Binop (Add Unchecked) (Method (Var "contents") "data" []) (Var "size"); lit 65536]);
            Do (Method (Var "contents") "resize" [Binop (Add Unchecked) (Var "size") (to_size (Method (Var "file") "gcount" []))])];
         Assign (Var "whole")
           (Binop And (Unop Not (Method (Var "file") "bad" []))
              (Binop LessEq (Method (Var "contents") "size" []) (lit 16777211)))] []];
   some_if (Var "whole") (Call "std::move" [] [Var "contents"])].

(** Write [content] through a stream opened by [args], and close it: only then
    has all been written, or not. *)
Definition written_body (args : list Term) (content : Term) : list Stmt :=
  [Declare "file" (Name (lib "ofstream")) args;
   Do (Binop Shl (Var "file") content);
   Do (Method (Var "file") "close" []);
   Return (Unop Not (Method (Var "file") "fail" []))].
Definition try_write_file_body (path content : Term) : list Stmt :=
  written_body [path; Verbatim (lib "ios::binary")] content.
Definition try_append_file_body (path content : Term) : list Stmt :=
  written_body [path; Binop BitOr (Verbatim (lib "ios::binary")) (Verbatim (lib "ios::app"))] content.

End Bodies.

(** [std::filesystem] in both flavours. *)
Definition try_remove_file_body (path : Term) : list Stmt :=
  [Declare "ec" (Name "std::error_code") [];
   Return (Call "std::filesystem::remove" [] [path; Var "ec"])].

End IOCpp.
