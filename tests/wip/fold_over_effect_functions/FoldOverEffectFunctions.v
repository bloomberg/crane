(** Crane bug: compile error, "use of undeclared identifier 'ITree'".  A list of
    functions answering actions is folded with an action as the accumulator.
    The [bind] in the function of the fold is left as a call of the library's
    [ITree.bind], although trees are erased:
      return ITree::bind<uint64_t, uint64_t>(_ec0, _ec1);
    With [fun m f => x <- m ;; Ret (S x)] the error is "no viable conversion",
    and with a list of numbers it compiles.
    Found by cranefuzz round 57 (hand probe in round 57).
    Expected: compiles; [t] prints "xy" and answers 8. *)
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
