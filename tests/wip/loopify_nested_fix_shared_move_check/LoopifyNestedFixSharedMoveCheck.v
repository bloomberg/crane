(** Crane bug, under [CRANE_CHECK_IR] only: extraction of [g] fails with
      Crane IR check (moved value read)
    [Loopify] with [SharedVariant].  The frame of the inner loop [go] saves
    the list [l] and its tail [r], [_call_go{.., std::move(l), r}]: [r] is a
    reference into the node of [l].  The node is shared and the new frame
    holds it, so the C++ reads no freed memory, and without the check it is
    right.  With the outer call's list not read in [go], or without
    [SharedVariant], the check accepts.
    Found by cranefuzz round 54 (FZ_LIB FZ_SEP).
    Expected: extracts; [t = 8]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Set Crane SharedVariant.
Module LoopifyNestedFixSharedMoveCheck.
Fixpoint g (l a : list nat) : nat :=
  match l with
  | [] => List.length a
  | h :: r =>
      (fix go (m : list bool) (acc : nat) {struct m} : nat :=
         match m with
         | [] => List.length l + g r a
         | _ :: q => go q 0
         end) [true] 6
  end.

Definition t : nat := g [1; 2; 3] [4; 5].
End LoopifyNestedFixSharedMoveCheck.

Crane Extraction "loopify_nested_fix_shared_move_check" LoopifyNestedFixSharedMoveCheck.
