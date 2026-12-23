(** Regression: a local fixpoint takes a record [job A] whose field
    answers an action of [A], is entered at a [job string] built from a
    string literal, and calls itself from a local function [f] called
    twice, at a [job string] built from [f]'s [string] binder.  A literal's
    type and the [string] an annotation names are one type: unification
    used to fail between them, so [f]'s result was left open, generalised
    into a type variable of its own, and the helper [f] lifted to returned
    a [T1] that its [bool] destination rejected under [CRANE_CHECK_IR=1].
    Expected: extracts; [t] prints nothing and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module LocalFixpointPolymorphicActionRecordIr.
Record job (A : Type) : Type :=
  mkjob { label : string; next : nat -> itree ioE A }.
Arguments mkjob {A} _ _.

Definition p : itree ioE bool :=
  (fix go (n : nat) (x : job string) {struct n} : itree ioE bool :=
     match n with
     | O => Ret true
     | S k =>
       let f := fun y : string => go k (mkjob y (fun _ => Ret y)) in
       f "a" ;; f "b"
     end) 1 (mkjob "c" (fun _ => Ret "c")).

Definition t : itree ioE nat := b <- p ;; Ret (if b then 1 else 2).
End LocalFixpointPolymorphicActionRecordIr.

Crane Extraction "local_fixpoint_polymorphic_action_record_ir" LocalFixpointPolymorphicActionRecordIr.
