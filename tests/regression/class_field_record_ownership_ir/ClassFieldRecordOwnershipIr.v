(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A record that is a field of a class, read through its instance and taken
    apart: the read is a call, whose answer the match takes by value.  Under
    [CRANE_CHECK_IR] this failed as "a record the plan reads in place is
    taken apart by value".  Found by cranefuzz (FZ_ADT).  [t = 2]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module ClassFieldRecordOwnershipIr.

Class Obs (A : Type) : Type := { obs : A -> nat; dft : A }.

Record r : Type := R { a : nat; b : list nat }.

Instance o : Obs r := {| obs := fun _ => 1; dft := R 1 [2] |}.

Definition t : nat := match @dft r _ with R q p => length p + q end.

End ClassFieldRecordOwnershipIr.

Crane Extraction "class_field_record_ownership_ir" ClassFieldRecordOwnershipIr.
