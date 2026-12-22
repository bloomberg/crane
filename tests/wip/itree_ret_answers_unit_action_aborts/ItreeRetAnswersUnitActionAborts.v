(** Crane bug: the program aborts with an uncaught [std::logic_error],
    "unreachable: impossible dependent match branch".  With the ITree library's
    notation [Ret], [go (RetF m)], an action answers an action that answers
    [unit].  [m] is performed where it should be returned, and there is
    nothing to return:
      crane::fn<void(std::monostate)> mk(uint64_t) {
        std::cout << "a";
        throw std::logic_error("unreachable: ..");
      }
    Next to [itree_ret_answers_action], whose inner action answers a [nat]
    and does not compile.
    Found by cranefuzz round 58 (hand probe after FZ_EFFX).
    Expected: runs; [t] prints "aa" and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ItreeRetAnswersUnitActionAborts.
Definition mk (n : nat) : itree ioE (itree ioE unit) := Ret (print "a").

Definition t : itree ioE nat := a <- mk 3 ;; a ;; a ;; Ret 1.
End ItreeRetAnswersUnitActionAborts.

Crane Extraction "itree_ret_answers_unit_action_aborts" ItreeRetAnswersUnitActionAborts.
