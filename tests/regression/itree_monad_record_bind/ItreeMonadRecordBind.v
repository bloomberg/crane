(** A record of the operations of a monad is made for [itree ioE], with
    [ITree.bind] under the binders of the field.  The record's carrier is a
    suspended action.  Next to [monad_class_itree_action_performed_early], an
    instance of a class.
    Found by cranefuzz round 59 (hand probe).
    Expected: [t] prints "t" and answers 2. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Recursion.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ItreeMonadRecordBind.
Record monad (M : Type -> Type) : Type := mkmonad
  { mret : forall A, A -> M A;
    mbind : forall A B, M A -> (A -> M B) -> M B }.

Definition io : monad (itree ioE) :=
  mkmonad _ (fun A x => Ret x) (fun A B m k => ITree.bind m k).

Definition t : itree ioE nat :=
  mbind _ io _ _ (print "t") (fun _ => mret _ io _ 2).
End ItreeMonadRecordBind.

Crane Extraction "itree_monad_record_bind" ItreeMonadRecordBind.
