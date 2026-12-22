(** A list of actions answering [unit], passed to a function of the
    standard library: its element type is that of a suspended action, not
    [void], and only the action taken out of the list is performed.
    Expected: [t] prints "y" only, and answers 1. *)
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
