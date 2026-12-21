(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Shared environment variable effect definitions (flavor-independent).

   Contains the effect inductive ([envE]) and smart constructors that are
   identical across library flavors. Flavor files ([Mapping/Std/Env.v], [Mapping/BDE/Env.v])
   re-export this module and add flavor-specific C++ extraction mappings.

   [set_env] and [unset_env] use POSIX calls that are the same in both
   flavors, so their extraction mappings live here.
*)
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Crane Require Import Monad.ITree.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** Process environment variables. *)
Inductive envE : Type -> Type :=
(** Look a variable up; [None] when it is unset. *)
| GetEnv : string -> envE (option string)
(** Set a variable, overwriting any existing value. *)
| SetEnv : string -> string -> envE unit
(** Remove a variable. *)
| UnsetEnv : string -> envE unit
(** The same two, saying whether they could. *)
| TrySetEnv : string -> string -> envE bool
| TryUnsetEnv : string -> envE bool.

(** Read the variable [name], [None] when unset. *)
Definition get_env {E} `{envE -< E} (name : string) : itree E (option string) :=
  embed (GetEnv name).
(** Bind [name] to [value] in the process environment. *)
Definition set_env {E} `{envE -< E} (name value : string) : itree E unit :=
  embed (SetEnv name value).
(** Remove [name] from the process environment. *)
Definition unset_env {E} `{envE -< E} (name : string) : itree E unit :=
  embed (UnsetEnv name).

(** Bind [name] to [value], or [false] if that cannot be: [name] is empty or
    has an equals sign, or there is no memory. *)
Definition try_set_env {E} `{envE -< E} (name value : string) : itree E bool :=
  embed (TrySetEnv name value).
(** Remove [name], set or not, or [false] if it cannot be a variable's. *)
Definition try_unset_env {E} `{envE -< E} (name : string) : itree E bool :=
  embed (TryUnsetEnv name).

(** The calls behind [try_set_env] and [try_unset_env], 0 where they could. *)
Definition try_set_env_cpp (name value : Term) : Term :=
  Binop Equal (Call "setenv" [] [Method name "c_str" []; Method value "c_str" []; lit 1]) (lit 0).
Definition try_unset_env_cpp (name : Term) : Term :=
  Binop Equal (Call "unsetenv" [] [Method name "c_str" []]) (lit 0).

(** [set_env] is POSIX [setenv] with overwrite on. *)
#[export] Instance set_env_mapping : OperationMapping (Ref (@set_env)) :=
  effect_cpp ["cstdlib"] ["name"; "value"]
    (Structured (Call "setenv" [] [Method (Arg "name") "c_str" []; Method (Arg "value") "c_str" []; lit 1])).

(** [unset_env] is POSIX [unsetenv]. *)
#[export] Instance unset_env_mapping : OperationMapping (Ref (@unset_env)) :=
  effect_cpp ["cstdlib"] ["name"]
    (Structured (Call "unsetenv" [] [Method (Arg "name") "c_str" []])).

(** [try_set_env] is [setenv] too. *)
#[export] Instance try_set_env_mapping : OperationMapping (Ref (@try_set_env)) :=
  effect_cpp ["cstdlib"] ["name"; "value"] (Structured (try_set_env_cpp (Arg "name") (Arg "value"))).

(** [try_unset_env] is [unsetenv] too. *)
#[export] Instance try_unset_env_mapping : OperationMapping (Ref (@try_unset_env)) :=
  effect_cpp ["cstdlib"] ["name"] (Structured (try_unset_env_cpp (Arg "name"))).
