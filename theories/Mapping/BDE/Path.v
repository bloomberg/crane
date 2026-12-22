(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Filesystem path effects for the BDE flavor.

   Re-exports shared definitions from [Effect/Path.v] and adds C++ extraction
   mappings targeting BDE where available, falling back to [std::filesystem]
   for operations without BDE equivalents.
*)
From Crane Require Extraction.
From Crane Require Import Mapping.BDE.
From Crane Require Export Effect.Path.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp PathCpp.
Local Open Scope pstring_scope.

(** The path [f] makes of [path], or the empty string on error. *)
Definition resolved_path (f : PrimString.string) (path : Term) : list Stmt :=
  [Declare "ec" (Name "std::error_code") [];
   Bind "resolved" (Call f [] [path; Var "ec"]);
   Return (Cond (Var "ec") (Build (Name "std::string") []) (Method (Var "resolved") "string" []))].

(** [relative]: the empty string on error. *)
Definition relative_body (path : Term) : list Stmt :=
  relative_then path [Return (Cond (Var "ec") (Build (Name "std::string") []) (Method (Var "resolved") "string" []))].

(**
   Safety: the [std::filesystem] path-normalization mappings use the
   non-throwing [std::error_code] overload so an invalid or inaccessible path
   degrades to the empty string rather than raising a [std::filesystem_error]
   that terminates the generated process. The Rocq effects carry no error
   channel (CWE-248 / CWE-755). The BDE predicate mappings
   ([isDirectory]/[isRegularFile]) already report failure by return value.
*)
#[export] Instance pathE_mapping (T : Type) : TypeMapping (pathE T) :=
  event_family ["filesystem"; "system_error"; "bdls_filesystemutil.h"]
    [event_statements (Ref (@Canonical)) (resolved_path "std::filesystem::canonical" (Arg "0"));
     event_statements (Ref (@Relative)) (relative_body (Arg "0"));
     event_statements (Ref (@Absolute)) (resolved_path "std::filesystem::absolute" (Arg "0"));
     event (Ref (@IsDirectory)) "bdls::FilesystemUtil::isDirectory(%a0)";
     event (Ref (@IsRegularFile)) "bdls::FilesystemUtil::isRegularFile(%a0)";
     event_statements (Ref (@TryCanonical)) (try_path "std::filesystem::canonical" (Arg "0"));
     event_statements (Ref (@TryRelative)) (try_relative_body (Arg "0"));
     event_statements (Ref (@TryAbsolute)) (try_path "std::filesystem::absolute" (Arg "0"))].

(** [canonical] is [std::filesystem::canonical], empty on error. *)
#[export] Instance canonical_mapping : OperationMapping (Ref (@canonical)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"]
    (Statements (resolved_path "std::filesystem::canonical" (Arg "path"))).
(** [relative] is [std::filesystem::relative] of the path made absolute, empty on error. *)
#[export] Instance relative_mapping : OperationMapping (Ref (@relative)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"]
    (Statements (relative_body (Arg "path"))).
(** [absolute] is [std::filesystem::absolute], empty on error. *)
#[export] Instance absolute_mapping : OperationMapping (Ref (@absolute)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"]
    (Statements (resolved_path "std::filesystem::absolute" (Arg "path"))).
(** [is_directory] is [bdls::FilesystemUtil::isDirectory]. *)
#[export] Instance is_directory_mapping : OperationMapping (Ref (@is_directory)) :=
  effect_cpp ["bdls_filesystemutil.h"] ["path"]
    (Expr "bdls::FilesystemUtil::isDirectory(%arg(path))").
(** [is_regular_file] is [bdls::FilesystemUtil::isRegularFile]. *)
#[export] Instance is_regular_file_mapping : OperationMapping (Ref (@is_regular_file)) :=
  effect_cpp ["bdls_filesystemutil.h"] ["path"]
    (Expr "bdls::FilesystemUtil::isRegularFile(%arg(path))").
(** [try_canonical] is [std::filesystem::canonical]. *)
#[export] Instance try_canonical_mapping : OperationMapping (Ref (@try_canonical)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"]
    (Statements (try_path "std::filesystem::canonical" (Arg "path"))).
(** [try_relative] is [std::filesystem::relative] of the path made absolute. *)
#[export] Instance try_relative_mapping : OperationMapping (Ref (@try_relative)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"]
    (Statements (try_relative_body (Arg "path"))).
(** [try_absolute] is [std::filesystem::absolute]. *)
#[export] Instance try_absolute_mapping : OperationMapping (Ref (@try_absolute)) :=
  effect_cpp ["filesystem"; "system_error"] ["path"]
    (Statements (try_path "std::filesystem::absolute" (Arg "path"))).
