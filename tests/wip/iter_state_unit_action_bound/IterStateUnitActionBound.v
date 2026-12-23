(** Crane bug: compile error, "no viable conversion from 'pair<[...],
    __unwrap_ref_decay_t<crane::fn<void (std::monostate)>>>' to 'pair<[...],
    crane::fn<std::monostate (std::monostate)>>'".  The state of an
    [ITree.iter] holds an action answering [unit], and a step binds an action
    that answers the next one.  The variable bound is a
    [crane::fn<void(..)>]:
      return std::..(std::make_pair(k0, std::move(z)));
    An action answering a [nat] compiles, and so does a state passed on
    without the [bind].
    Found by cranefuzz round 59 (FZ_EFFX).
    Expected: compiles; [t] prints "qa" and answers 4. *)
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
