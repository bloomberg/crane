(** Crane bug: compile error, "no viable conversion from 'void (const
    std::string &)' to 'crane::fn<std::monostate (std::string)>'".  A list
    holds a function to actions answering [unit] that has a name, by a
    definition or by a [let], and is passed to [each].  The elements are
    [crane::fn<std::monostate(..)>], and the function answers [void]:
      List<crane::fn<std::monostate(std::string)>>::cons(w, ..)
    [each] answers by the ITree library's notation [Ret], [go (RetF tt)];
    with the [Ret] of [Crane.Monad.ITree] it compiles.
    A lambda written in the list, a function parameter, and a function to
    actions answering a [nat] compile.
    This compiled at c1263ade3, before the fixes of the round 58 tests.
    Next to [unit_action_variable_polymorphic_argument], where an action and
    not a function is held.
    Found by cranefuzz round 59 (FZ_EFFX).
    Expected: compiles; [t] prints "zz" and answers 1, [t_let]
    prints "zz" and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module PrintingFunctionInList.
Fixpoint each {A : Type} (f : A -> itree ioE unit) (l : list A)
  : itree ioE unit :=
  match l with [] => Ret tt | x :: r => f x ;; each f r end.

Definition w (s : string) : itree ioE unit := print s.

Definition t : itree ioE nat :=
  each (fun g : string -> itree ioE unit => g "z") [fun x => print x; w] ;;
  Ret 1.

Definition t_let : itree ioE nat :=
  let v : string -> itree ioE unit := fun s => print s in
  each (fun g : string -> itree ioE unit => g "z") [v; v] ;; Ret 1.
End PrintingFunctionInList.

Crane Extraction "printing_function_in_list" PrintingFunctionInList.
