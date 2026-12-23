(** An action answers another action through [Ret] as the ITree library
    defines it, [go (RetF m)]: [RetF] is read at the type of the slot that
    holds it, so [m] is held suspended, not performed where it is built.
    [t] runs the answered action twice and prints "maa", answering 6;
    [t_both] gets an action back inside a pair and prints "z", answering 6. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ItreeRetAnswersAction.
Definition mk (n : nat) : itree ioE (itree ioE nat) :=
  print "m" ;; Ret (print "a" ;; Ret n).

Definition t : itree ioE nat := a <- mk 3 ;; x <- a ;; y <- a ;; Ret (x + y).

Definition both {A B : Type} (m : itree ioE A) (k : itree ioE B)
  : itree ioE (A * B) :=
  x <- m ;; y <- k ;; Ret (x, y).

Definition t_both : itree ioE nat :=
  '(a, m) <- both (Ret 1) (Ret (print "z" ;; Ret 5)) ;; x <- m ;; Ret (a + x).
End ItreeRetAnswersAction.

Crane Extraction "itree_ret_answers_action" ItreeRetAnswersAction.
