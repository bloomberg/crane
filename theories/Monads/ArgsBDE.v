(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Program arguments for the BDE flavor.

   Re-exports shared definitions from [ArgsDefs.v], which describes them, and
   adds C++ extraction mappings to what the generated [main] records
   ([crane_args.h]).
*)
From Crane Require Extraction.
From Crane Require Import Mapping.BDE.
From Crane Require Export Monads.ArgsDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** [get_arguments]: a list of all but the first, the last put in it first. *)
Definition get_arguments_body : list Stmt :=
  [Init "list" ResultType (Call "List<bsl::string>::nil" [] []);
   Init "count" (Int Size) (Method (Verbatim "crane::arguments") "size" []);
   While (Binop Greater (Var "count") (lit 1))
     [Assign (Var "count") (Binop (Sub Unchecked) (Var "count") (lit 1));
      Assign (Var "list")
        (Call "List<bsl::string>::cons" []
           [Method (Verbatim "crane::arguments") "at" [Var "count"]; Call "std::move" [] [Var "list"]])];
   Return (Var "list")].

(** [program_name]: the first, if there is one. *)
Definition program_name_body : list Stmt :=
  [Return (Cond (Method (Verbatim "crane::arguments") "empty" []) (Build ResultType [])
             (Build ResultType [Method (Verbatim "crane::arguments") "front" []]))].

(** [argsE] events, by the statements above. *)
#[export] Instance argsE_mapping (T : Type) : TypeMapping (argsE T) :=
  event_family ["crane_args.h"; "cstddef"; "bsl_string.h"; "utility"]
    [event_statements (Ref (@GetArguments)) get_arguments_body;
     event_statements (Ref (@ProgramName)) program_name_body].

(** [get_arguments] copies what [main] recorded. *)
#[export] Instance get_arguments_mapping : OperationMapping (Ref (@get_arguments)) :=
  effect_cpp ["crane_args.h"; "cstddef"; "bsl_string.h"; "utility"] [] (Statements get_arguments_body).
(** [program_name] copies what [main] recorded. *)
#[export] Instance program_name_mapping : OperationMapping (Ref (@program_name)) :=
  effect_cpp ["crane_args.h"; "bsl_string.h"] [] (Statements program_name_body).
