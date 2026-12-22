(** Crane bug: compile error, "field has incomplete type 'void'".  A list of
    actions answering [unit] is written with the element type [void] when it is
    passed to a function of the standard library:
      List<void>::cons(..)
    ([List<std::monostate>] when it is passed to a function on lists of
    actions.)
    Found by cranefuzz round 57 (hand probe after FZ_EFF).
    Expected: compiles; [t] prints "y" only, and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ActionListNthVoidElement.
Definition choose (n : nat) : itree ioE unit :=
  nth n [print "x"; print "y"] (Ret tt).

Definition t : itree ioE nat := choose 1 ;; Ret 1.
End ActionListNthVoidElement.

Crane Extraction "action_list_nth_void_element" ActionListNthVoidElement.
