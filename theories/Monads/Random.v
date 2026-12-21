(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Randomness effects for the standard library flavor.

   Re-exports shared definitions from [RandomDefs.v], which describes them, and
   adds C++ extraction mappings to [<random>].
*)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.
From Crane Require Export Monads.RandomDefs.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp RandomCpp.
Local Open Scope pstring_scope.

(** A handle is a shared engine. *)
#[export] Instance generator_mapping : TypeMapping generator :=
  value_type ["memory"; "random"] (generator_type "std") RetainIdentity.

(** The headers of the operations. *)
Definition random_headers : list PrimString.string :=
  ["algorithm"; "cstddef"; "cstdint"; "functional"; "memory"; "random"; "string"].

(** [randomE] events, by the C++ of [RandomCpp]. *)
#[export] Instance randomE_mapping (T : Type) : TypeMapping (randomE T) :=
  event_family random_headers
    [event_statements (Ref (@NewGenerator)) [Return (new_generator_body "std" (Arg "0"))];
     event_statements (Ref (@RandomInt)) [Return (random_int_body (Arg "0"))];
     event_statements (Ref (@SystemInt)) system_int_body;
     event_statements (Ref (@SystemBytes)) (system_bytes_body "std" (Arg "0"))].

(** [new_generator] is an engine seeded with the number. *)
#[export] Instance new_generator_mapping : OperationMapping (Ref (@new_generator)) :=
  effect_cpp ["memory"; "random"; "cstdint"] ["seed"] (Structured (new_generator_body "std" (Arg "seed"))).
(** [random_int] is the engine's next number, without its last bit. *)
#[export] Instance random_int_mapping : OperationMapping (Ref (@random_int)) :=
  effect_cpp ["random"; "cstdint"] ["g"] (Structured (random_int_body (Arg "g"))).
(** [system_int] asks [std::random_device]. *)
#[export] Instance system_int_mapping : OperationMapping (Ref (@system_int)) :=
  effect_cpp ["random"; "cstdint"] [] (Statements system_int_body).
(** [system_bytes] asks [std::random_device] for each byte. *)
#[export] Instance system_bytes_mapping : OperationMapping (Ref (@system_bytes)) :=
  effect_cpp random_headers ["n"] (Statements (system_bytes_body "std" (Arg "n"))).
