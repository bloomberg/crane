(** [Loopify] with [SharedVariant].  The frame of the inner loop [go] saves the
    list [l] and its tail [r], [_call_go{.., std::move(l), r}]: [r] is a
    reference into the node of [l], which is counted, and which the new frame
    holds as it reads [r].  Under [CRANE_CHECK_IR] this was reported as a
    read of a moved value.  Found by cranefuzz (FZ_LIB FZ_SEP).  [t = 8]. *)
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
