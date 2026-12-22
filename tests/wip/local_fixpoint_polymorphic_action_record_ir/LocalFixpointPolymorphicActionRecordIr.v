(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the typed fit
    check: a value of a type variable put in a slot of type [bool]
    (destination, unrelated).  A local fixpoint takes a record [job A] whose
    field answers an action of [A], and calls itself from a local function
    that is called twice.  With a record that is not polymorphic, or whose
    field is an [A], or with the [Ret] of [Crane.Monad.ITree] in place of the
    ITree library's notation, the check accepts.  The C++ is right with the check
    off.
    Found by cranefuzz round 58 (FZ_EFFX).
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
