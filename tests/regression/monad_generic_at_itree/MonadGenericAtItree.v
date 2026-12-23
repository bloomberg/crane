(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Functions over any monad, and over any with an [iter], are called at
    [itree ioE] with the ITree library's own instances, [Monad_itree] and
    [MonadIter_itree].  In the erased mode those are dictionaries of suspended
    actions (theories/cpp/crane_action.h): an action passed is performed each
    time the function runs it.
    Expected: [t] prints "aab" and answers 5, [u] prints "ccc" and answers
    9. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Basics.CategoryOps.
From ExtLib Require Import Structures.Monad.
Import ITreeNotations MonadNotation.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module MonadGenericAtItree.

Definition twice {m : Type -> Type} `{Monad m} (a : m unit) (b : m nat) : m nat :=
  bind a (fun _ => bind a (fun _ => bind b (fun n => ret (S n)))).

Definition count {m : Type -> Type} `{Monad m} `{Basics.Basics.MonadIter m} (a : m unit) (n : nat) : m nat :=
  Basics.Basics.iter
    (fun n : nat => bind a (fun _ => ret (match n with O => inr 9 | S k => inl k end))) n.

Definition t : itree ioE nat := twice (print "a") (print "b" ;; Ret 4).

Definition u : itree ioE nat := @count (itree ioE) _ (@MonadIter_itree ioE) (print "c") 2.

End MonadGenericAtItree.

Crane Extraction "monad_generic_at_itree" MonadGenericAtItree.
