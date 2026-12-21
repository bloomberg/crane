(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Environment variable effects for the standard library flavor.

   Re-exports shared definitions from [EnvDefs.v] and adds C++ extraction
   mappings targeting the standard library ([std::]).
*)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.
From Crane Require Export Monads.EnvDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** [get_env]: a copy of what [std::getenv] finds, if anything. *)
Definition get_env_body (name : Term) : list Stmt :=
  [Bind "value" (Call "std::getenv" [] [Method name "c_str" []]);
   Return (Cond (Var "value") (Build ResultType [Var "value"]) (Build ResultType []))].

(** [envE] events: [std::getenv] wrapped into a [std::optional<std::string>],
    POSIX [setenv]/[unsetenv]. *)
#[export] Instance envE_mapping (T : Type) : TypeMapping (envE T) :=
  event_family ["cstdlib"; "optional"; "string"]
    [event_statements (Ref (@GetEnv)) (get_env_body (Arg "0"));
     event (Ref (@SetEnv)) "setenv(%a0.c_str(), %a1.c_str(), 1)";
     event (Ref (@UnsetEnv)) "unsetenv(%a0.c_str())";
     event_statements (Ref (@TrySetEnv)) [Return (try_set_env_cpp (Arg "0") (Arg "1"))];
     event_statements (Ref (@TryUnsetEnv)) [Return (try_unset_env_cpp (Arg "0"))]].

(** [get_env] copies the [std::getenv] result into a
    [std::optional<std::string>]. *)
#[export] Instance get_env_mapping : OperationMapping (Ref (@get_env)) :=
  effect_cpp ["cstdlib"; "optional"; "string"] ["name"]
    (Statements (get_env_body (Arg "name"))).
