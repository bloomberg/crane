(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Directory effects for the BDE flavor.

   Re-exports shared definitions from [Effect/Dir.v] and adds C++ extraction
   mappings targeting BDE.
*)
From Crane Require Extraction.
From Crane Require Import Mapping.BDE.
From Crane Require Export Effect.Dir.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp DirCpp.
Local Open Scope pstring_scope.

(** [current_path]: [bdls::FilesystemUtil::getWorkingDirectory]. *)
Definition current_path_body : list Stmt :=
  [Declare "dir" ResultType [];
   Do (Call "bdls::FilesystemUtil::getWorkingDirectory" [] [Unop AddressOf (Var "dir")]);
   Return (Var "dir")].

(**
   Safety: the BDE create/remove/getWorkingDirectory mappings already report
   failure by return value rather than throwing. [list_directory] uses the
   non-throwing [std::error_code] overload of [directory_iterator] so an
   invalid or raced path degrades to an empty list instead of terminating the
   process (CWE-248 / CWE-755), and caps the number of entries it
   accumulates so a huge or adversarial directory cannot exhaust memory
   (CWE-400).
*)
#[export] Instance dirE_mapping (T : Type) : TypeMapping (dirE T) :=
  event_family ["crane_list.h"; "bdls_filesystemutil.h"; "filesystem"; "system_error"]
    [event (Ref (@CreateDirectory)) "(bdls::FilesystemUtil::createDirectories(%a0.c_str(), true) == 0)";
     event (Ref (@RemoveDirectory)) "(bdls::FilesystemUtil::remove(%a0.c_str(), true) == 0)";
     event_statements (Ref (@ListDirectory)) (list_directory_body (Arg "0"));
     event_statements (Ref (@CurrentPath)) current_path_body;
     event_statements (Ref (@TryListDirectory)) (try_list_directory_body (Arg "0"));
     event_statements (Ref (@TryCurrentPath)) try_current_path_body].

(** [create_directory] is [bdls::FilesystemUtil::createDirectories]. *)
#[export] Instance create_directory_mapping : OperationMapping (Ref (@create_directory)) :=
  effect_cpp ["bdls_filesystemutil.h"] ["path"]
    (Expr "(bdls::FilesystemUtil::createDirectories(%arg(path).c_str(), true) == 0)").

(** [remove_directory] is a recursive [bdls::FilesystemUtil::remove]. *)
#[export] Instance remove_directory_mapping : OperationMapping (Ref (@remove_directory)) :=
  effect_cpp ["bdls_filesystemutil.h"] ["path"]
    (Expr "(bdls::FilesystemUtil::remove(%arg(path).c_str(), true) == 0)").

(** [list_directory] falls back to [std::filesystem::directory_iterator],
    keeping at most 65536 names. *)
#[export] Instance list_directory_mapping : OperationMapping (Ref (@list_directory)) :=
  effect_cpp ["bdls_filesystemutil.h"; "crane_list.h"; "filesystem"; "system_error"] ["path"]
    (Statements (list_directory_body (Arg "path"))).

(** [current_path] is [bdls::FilesystemUtil::getWorkingDirectory]. *)
#[export] Instance current_path_mapping : OperationMapping (Ref (@current_path)) :=
  effect_cpp ["bdls_filesystemutil.h"] []
    (Statements current_path_body).

(** [try_list_directory] is [try_list_directory_body]. *)
#[export] Instance try_list_directory_mapping : OperationMapping (Ref (@try_list_directory)) :=
  effect_cpp ["crane_list.h"; "filesystem"; "system_error"; "cstddef"; "utility"] ["path"]
    (Statements (try_list_directory_body (Arg "path"))).

(** [try_current_path] is [try_current_path_body]. *)
#[export] Instance try_current_path_mapping : OperationMapping (Ref (@try_current_path)) :=
  effect_cpp ["filesystem"; "system_error"] []
    (Statements try_current_path_body).
