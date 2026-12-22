(** Crane bug: compile error, "no matching function for call to 'seqM'".  A
    list, an option or a pair holding an action that answers [unit] is passed
    to a polymorphic function.  The caller builds a [crane::fn<void(..)>], and
    the function, at [A := std::monostate], takes a
    [crane::fn<std::monostate(..)>]:
      run<std::monostate>(std::make_optional<
          crane::fn<void(std::monostate)>>(..), ..)
    At [nat] it compiles, and so does an action passed by itself.
    These compiled at 8d302b410, before actions held as values were suspended;
    an option of a function [A -> itree ioE A] did not.
    Found by cranefuzz round 58 (FZ_EFFX).
    Expected: compiles; [t] prints "ab" and answers 2, [t_option]
    prints "a" and answers 1. *)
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
