(** Crane bug: compile error, "no viable conversion from '(lambda ..)' to
    'crane::fn<..>'".  A list of functions [A -> itree ioE A] is passed to a
    polymorphic function at [A := nat -> nat].  The function an element
    answers is hoisted and erased, and answered as a [crane::obj]:
      static const auto erased_fn = crane::immortal(crane_erase_fn(..));
      .. [=](crane::fn<uint64_t(uint64_t)>) { ..
           return crane::obj(erased_fn); }
    At [A := nat], or with the [Ret] of [Crane.Monad.ITree] in place of the
    ITree library's notation, it compiles.  Next to
    [action_answering_function_polymorphic_choice], which fails
    with either [Ret].
    Found by cranefuzz round 58 (FZ_EFFX).
    Expected: compiles; [t] prints "a" and answers 4. *)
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
