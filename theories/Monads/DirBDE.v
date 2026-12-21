(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Directory effects for the BDE flavor.

   Re-exports shared definitions from [DirDefs.v] and adds C++ extraction
   mappings targeting BDE.
*)
From Crane Require Extraction.
From Crane Require Import Mapping.BDE.
From Crane Require Export Monads.DirDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** [list_directory]: the names in the directory [path], at most 65536, the
    last read first; what was read before an error.  The directory is closed
    before the statements after it run. *)
Definition list_directory_body (path : Term) : list Stmt :=
  let iterator := Name "std::filesystem::directory_iterator" in
  [Init "entries" ResultType (Call "List<bsl::string>::nil" [] []);
   Block
     [Declare "ec" (Name "std::error_code") [];
      Init "count" (Int Size) (lit 0);
      Declare "entry" iterator [path; Var "ec"];
      While (Binop And (Binop And (Unop Not (Var "ec")) (Binop NotEqual (Var "entry") (Build iterator [])))
               (Binop Less (Var "count") (lit 65536)))
        [Assign (Var "entries")
           (Call "List<bsl::string>::cons" []
              [Method (Method (Method (Unop Deref (Var "entry")) "path" []) "filename" []) "string" [];
               Call "std::move" [] [Var "entries"]]);
         Do (Method (Var "entry") "increment" [Var "ec"]);
         Assign (Var "count") (Binop (Add Unchecked) (Var "count") (lit 1))]];
   Return (Var "entries")].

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
  event_family ["bdls_filesystemutil.h"; "filesystem"; "system_error"]
    [event (Ref (@CreateDirectory)) "(bdls::FilesystemUtil::createDirectories(%a0.c_str(), true) == 0)";
     event (Ref (@RemoveDirectory)) "(bdls::FilesystemUtil::remove(%a0.c_str(), true) == 0)";
     event_statements (Ref (@ListDirectory)) (list_directory_body (Arg "0"));
     event_statements (Ref (@CurrentPath)) current_path_body].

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
  effect_cpp ["bdls_filesystemutil.h"; "filesystem"; "system_error"] ["path"]
    (Statements (list_directory_body (Arg "path"))).

(** [current_path] is [bdls::FilesystemUtil::getWorkingDirectory]. *)
#[export] Instance current_path_mapping : OperationMapping (Ref (@current_path)) :=
  effect_cpp ["bdls_filesystemutil.h"] []
    (Statements current_path_body).
