(** The state of an [ITree.iter] holds an action answering [unit], and a step
    binds an action that answers the next one.  The variable bound and the state
    are of one type, [crane::fn<std::monostate()>].
    Found by cranefuzz round 59 (FZ_EFFX).
    Expected: [t] prints "qa" and answers 4. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Recursion.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module IterStateUnitActionBound.
Definition t : itree ioE nat :=
  m <- ITree.iter (fun s : nat * itree ioE unit =>
         let (k, y) := s in
         match k with
         | O => Ret (inr y)
         | S k => z <- (print "q" ;; Ret y) ;; Ret (inl (k, z))
         end) (1, print "a") ;;
  m ;; Ret 4.
End IterStateUnitActionBound.

Crane Extraction "iter_state_unit_action_bound" IterStateUnitActionBound.
