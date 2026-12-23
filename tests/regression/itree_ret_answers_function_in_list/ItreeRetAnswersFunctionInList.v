(** A list of functions [A -> itree ioE A] is passed to a polymorphic
    function at [A := nat -> nat], each element answering a function
    through the ITree library's [Ret].  The tree's event family is opaque
    to C++, which says nothing about how the answer is held, so the element
    returns the closure as itself, not boxed.  [t] prints "a" and answers
    4. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ItreeRetAnswersFunctionInList.
Definition chain {A : Type} (l : list (A -> itree ioE A)) (x : A)
  : itree ioE A :=
  fold_left (fun m f => y <- m ;; f y) l (Ret x).

Definition t : itree ioE nat :=
  f <- chain [fun _ : nat -> nat => print "a" ;; Ret (fun n => n + 1)]
             (fun n => n) ;;
  Ret (f 3).
End ItreeRetAnswersFunctionInList.

Crane Extraction "itree_ret_answers_function_in_list" ItreeRetAnswersFunctionInList.
