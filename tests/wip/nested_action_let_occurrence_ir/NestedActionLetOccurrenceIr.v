(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the check of the
    frozen program.  An action named by a [let] itself names an action by a
    [let] and uses it.  A local function answering an action in the body of
    another one does the same ([t_fun]).  With the inner [let] in an argument,
    or in a pure program, it is accepted.  The C++ is right with the check
    off.
    Found by cranefuzz round 58 (FZ_EFF).
    Expected: extracts; [t] prints "bbbb" and answers 1, [t_fun]
    prints "4353" and answers 3. *)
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
