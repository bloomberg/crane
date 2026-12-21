(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Mutable vector effects for the BDE flavor.

    Re-exports shared definitions from [External/Vector.v] and adds the
    [bsl::vector] C++ type mapping. *)
From Crane Require Extraction.
From Crane Require Import Mapping.BDE.
From Crane Require Export External.Vector.

From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

(** [vector A] is [bsl::vector] of [A], read by [const] reference. *)
#[export] Instance vector_mapping (A : Type) : TypeMapping (vector A) :=
  value_type ["bsl_vector.h"] (Apply "bsl::vector" [TypeArg (SourceType A)]) UnknownCopy.
