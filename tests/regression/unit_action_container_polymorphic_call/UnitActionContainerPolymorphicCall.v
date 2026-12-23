(** A list or an option holding actions that answer [unit], passed to a
    function polymorphic in the answer: the container's element is spelled
    [crane::fn<std::monostate(std::monostate)>], what the function's
    [fn<A(std::monostate)>] is at [A := unit], not [fn<void(..)>].  An
    action read out of the option is dereferenced before it is called.
    Expected: [t] prints "ab" and answers 2, [t_option] prints "a" and
    answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module UnitActionContainerPolymorphicCall.
Fixpoint seqM {A : Type} (l : list (itree ioE A)) : itree ioE (list A) :=
  match l with
  | [] => Ret []
  | m :: r => x <- m ;; xs <- seqM r ;; Ret (x :: xs)
  end.

Definition t : itree ioE nat :=
  l <- seqM [print "a"; print "b"] ;; Ret (List.length l).

Definition run {A : Type} (o : option (itree ioE A)) (d : itree ioE A)
  : itree ioE A :=
  match o with Some m => m | None => d end.

Definition t_option : itree ioE nat := run (Some (print "a")) (Ret tt) ;; Ret 1.
End UnitActionContainerPolymorphicCall.

Crane Extraction "unit_action_container_polymorphic_call" UnitActionContainerPolymorphicCall.
