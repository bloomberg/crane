(** Crane bug: compile error, "no viable conversion from returned value of type
    'fn<void (std::monostate)>' to function return type 'fn<std::monostate
    (std::monostate)>'".  An argument of a polymorphic function is a match
    whose branches answer actions answering [unit].  The match becomes a
    lambda answering [crane::fn<void(..)>].  Without the match, or at [nat],
    it compiles.
    Found by cranefuzz round 59 (FZ_EFFX).
    Expected: compiles; [t] prints "b" and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Recursion.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module MatchAnsweringUnitActionArgument.
Definition orelse {A : Type} (m : itree ioE (option A)) (k : itree ioE A)
  : itree ioE A :=
  o <- m ;; match o with Some x => Ret x | None => k end.

Definition f (n : nat) : itree ioE unit :=
  m <- orelse (Ret None)
         (match n with O => Ret (Ret tt) | S _ => Ret (print "b") end) ;;
  m.

Definition t : itree ioE nat := f 1 ;; Ret 1.
End MatchAnsweringUnitActionArgument.

Crane Extraction "match_answering_unit_action_argument" MatchAnsweringUnitActionArgument.
