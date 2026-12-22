(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Directory effects using [std::filesystem].

   Re-exports shared definitions from [Effect/Dir.v] and adds C++ extraction
   mappings targeting the standard library.
*)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.
From Crane Require Export Effect.Dir.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp DirCpp.
Local Open Scope pstring_scope.

(** [current_path]: the working directory, or the empty string on error. *)
Definition current_path_body : list Stmt :=
  [Declare "ec" (Name "std::error_code") [];
   Bind "dir" (Call "std::filesystem::current_path" [] [Var "ec"]);
   Return (Cond (Var "ec") (Build ResultType []) (Method (Var "dir") "string" []))].

(**
   Safety: every mapping uses the non-throwing [std::error_code] overload so an
   invalid, inaccessible, or raced path degrades to the neutral result
   ([false] / empty list / empty string) instead of raising a
   [std::filesystem_error] that terminates the generated process (CWE-248 /
   CWE-755). [list_directory] additionally caps the number of
   entries it accumulates so a huge or adversarial directory cannot exhaust
   memory (CWE-400); on the cap or on any iteration error it
   returns the entries gathered so far.
*)
#[export] Instance dirE_mapping (T : Type) : TypeMapping (dirE T) :=
  event_family ["crane_list.h"; "filesystem"; "system_error"; "cstddef"; "utility"]
    [event_statements (Ref (@CreateDirectory)) (succeeds "std::filesystem::create_directories" [Arg "0"]);
     event_statements (Ref (@RemoveDirectory)) (succeeds "std::filesystem::remove_all" [Arg "0"]);
     event_statements (Ref (@ListDirectory)) (list_directory_body (Arg "0"));
     event_statements (Ref (@CurrentPath)) current_path_body;
     event_statements (Ref (@TryListDirectory)) (try_list_directory_body (Arg "0"));
     event_statements (Ref (@TryCurrentPath)) try_current_path_body].

(** [create_directory] is [std::filesystem::create_directories]. *)
#[export] Instance create_directory_mapping : OperationMapping (Ref (@create_directory)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"]
    (Statements (succeeds "std::filesystem::create_directories" [Arg "path"])).

(** [remove_directory] is [std::filesystem::remove_all]. *)
#[export] Instance remove_directory_mapping : OperationMapping (Ref (@remove_directory)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"]
    (Statements (succeeds "std::filesystem::remove_all" [Arg "path"])).

(** [list_directory] walks a [std::filesystem::directory_iterator],
    keeping at most 65536 names. *)
#[export] Instance list_directory_mapping : OperationMapping (Ref (@list_directory)) :=
  effect_cpp ["crane_list.h"; "filesystem"; "system_error"; "cstddef"; "utility"] ["path"]
    (Statements (list_directory_body (Arg "path"))).

(** [current_path] is [std::filesystem::current_path], empty on error. *)
#[export] Instance current_path_mapping : OperationMapping (Ref (@current_path)) :=
  effect_cpp ["filesystem"; "system_error"] []
    (Statements current_path_body).

(** [try_list_directory] is [try_list_directory_body]. *)
#[export] Instance try_list_directory_mapping : OperationMapping (Ref (@try_list_directory)) :=
  effect_cpp ["crane_list.h"; "filesystem"; "system_error"; "cstddef"; "utility"] ["path"]
    (Statements (try_list_directory_body (Arg "path"))).

(** [try_current_path] is [try_current_path_body]. *)
#[export] Instance try_current_path_mapping : OperationMapping (Ref (@try_current_path)) :=
  effect_cpp ["filesystem"; "system_error"] []
    (Statements try_current_path_body).
