(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Directory effects using [std::filesystem].

   Re-exports shared definitions from [DirDefs.v] and adds C++ extraction
   mappings targeting the standard library.
*)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.
From Crane Require Export Monads.DirDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** [f] on [args] and an error code, [true] where it reports none. *)
Definition succeeds (f : PrimString.string) (args : list Term) : list Stmt :=
  [Declare "ec" (Name "std::error_code") [];
   Do (Call f [] (args ++ [Var "ec"]));
   Return (Unop Not (Var "ec"))].

(** [list_directory]: the names in the directory [path], at most 65536, the
    last read first; what was read before an error.  The directory is closed
    before the statements after it run. *)
Definition list_directory_body (path : Term) : list Stmt :=
  let iterator := Name "std::filesystem::directory_iterator" in
  [Init "entries" ResultType (Call "List<std::string>::nil" [] []);
   Block
     [Declare "ec" (Name "std::error_code") [];
      Init "count" (Int Size) (lit 0);
      Declare "entry" iterator [path; Var "ec"];
      While (Binop And (Binop And (Unop Not (Var "ec")) (Binop NotEqual (Var "entry") (Build iterator [])))
               (Binop Less (Var "count") (lit 65536)))
        [Assign (Var "entries")
           (Call "List<std::string>::cons" []
              [Method (Method (Method (Unop Deref (Var "entry")) "path" []) "filename" []) "string" [];
               Call "std::move" [] [Var "entries"]]);
         Do (Method (Var "entry") "increment" [Var "ec"]);
         Assign (Var "count") (Binop (Add Unchecked) (Var "count") (lit 1))]];
   Return (Var "entries")].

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
  event_family ["filesystem"; "system_error"; "cstddef"; "utility"]
    [event_statements (Ref (@CreateDirectory)) (succeeds "std::filesystem::create_directories" [Arg "0"]);
     event_statements (Ref (@RemoveDirectory)) (succeeds "std::filesystem::remove_all" [Arg "0"]);
     event_statements (Ref (@ListDirectory)) (list_directory_body (Arg "0"));
     event_statements (Ref (@CurrentPath)) current_path_body].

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
  effect_cpp ["filesystem"; "system_error"; "cstddef"; "utility"] ["path"]
    (Statements (list_directory_body (Arg "path"))).

(** [current_path] is [std::filesystem::current_path], empty on error. *)
#[export] Instance current_path_mapping : OperationMapping (Ref (@current_path)) :=
  effect_cpp ["filesystem"; "system_error"] []
    (Statements current_path_body).
