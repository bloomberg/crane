(** A list of functions answering actions, folded with an action as the
    accumulator: the accumulator is held suspended, and the [bind] in the
    fold's function is written in sequence, not as a call of [ITree.bind].
    Expected: [t] prints "xy" and answers 8. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module FoldOverEffectFunctions.
Definition run_all (l : list (nat -> itree ioE nat)) (n : nat) : itree ioE nat :=
  fold_left (fun (m : itree ioE nat) f => x <- m ;; f x) l (Ret n).

Definition t : itree ioE nat :=
  run_all [(fun n => print "x" ;; Ret (S n)); (fun n => print "y" ;; Ret (n * 2))] 3.
End FoldOverEffectFunctions.

Crane Extraction "fold_over_effect_functions" FoldOverEffectFunctions.
