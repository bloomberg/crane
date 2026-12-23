(** An action named by a [let] that itself names an action by a [let] and
    uses it ([t]), and a local function answering an action that binds
    another one in its body ([t_fun]).  The outer binding is lifted to a
    helper whose template head names the type variables minted for it and
    for everything inside it, the inner binding's included; the inner one is
    lowered under that head and passes the IR check.  [t] prints "bbbb" and
    answers 1, [t_fun] prints "4353" and answers 3. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module NestedActionLetOccurrenceIr.
Definition t : itree ioE nat :=
  let a := (let b := print "b" in b ;; b) in a ;; a ;; Ret 1.

Definition show (n : nat) : itree ioE unit :=
  print (match n with 3 => "3" | 4 => "4" | _ => "5" end).

Definition t_fun : itree ioE nat :=
  let f : nat -> itree ioE nat := fun x =>
    (let g : nat -> itree ioE nat := fun y => show y ;; Ret y in g x ;; g 3) in
  f 4 ;; f 5.
End NestedActionLetOccurrenceIr.

Crane Extraction "nested_action_let_occurrence_ir" NestedActionLetOccurrenceIr.
