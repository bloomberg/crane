(** Crane bug: compile error, "no viable conversion from returned value of type
    'uint64_t' to function return type 'crane::fn<uint64_t (std::monostate)>'".
    An action answers another action, and [Ret] is the notation of the ITree
    library, [go (RetF m)], as in every file that imports [ITree] last.  [m]
    is performed on the spot where its type is a suspended action:
      crane::fn<uint64_t(std::monostate)> mk(uint64_t n) { return n; }
    With the [Ret] of [Crane.Monad.ITree] it is right, and so is an answer
    that holds the action, [Ret (Some m)].
    At 8d302b410, before actions held as values were suspended, [t] compiled
    but performed the inner action at the wrong time.
    Found by cranefuzz round 58 (FZ_EFFX).
    Expected: compiles; [t] prints "maa" and answers 6, [t_both]
    prints "z" and answers 6. *)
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
