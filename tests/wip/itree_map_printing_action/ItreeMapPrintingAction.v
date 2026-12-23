(** Crane bug: compile error, "variable has incomplete type 'void'".
    [ITree.map] over an operation answering [unit], written in place:
      void print1 = std::cout << "b";
    Over an action answering a [nat], or a [unit] action that is a parameter,
    it compiles.  Next to tests/regression/itree_map_effect_operation.
    Found by cranefuzz round 59 (hand probe).
    Expected: compiles; [t] prints "b" and answers 3. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Recursion.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ItreeMapPrintingAction.
Definition t : itree ioE nat := ITree.map (fun _ => 3) (print "b").
End ItreeMapPrintingAction.

Crane Extraction "itree_map_printing_action" ItreeMapPrintingAction.
