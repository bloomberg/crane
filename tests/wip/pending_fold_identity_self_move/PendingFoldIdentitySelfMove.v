(** Crane bug: compile error under [-Werror], "explicitly moving variable of
    type 'List<uint64_t>' to itself [-Wself-move]".  [f] is a member function
    of [d] whose recursive call is bound to [v] and folded over a constant
    empty list.  The fold is reduced to [v], so nothing is left to do after
    the call, but the pending loop is still written:
      while (_pending != 0) { _result = std::move(_result); --_pending; }
    The type [e] must come first, which makes [f] a member function; a function
    outside its type needs [Loopify].
    Found by cranefuzz round 56 (FZ_ADT, with NatGMP).
    Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module PendingFoldIdentitySelfMove.
Inductive e : Type := E : e | F : nat -> e.
Inductive d : Type := K : list nat -> d | L : d -> d.

Fixpoint f (t : d) : list nat :=
  match t with
  | K l => l
  | L u =>
    let v := f u in
    fold_right (fun (x : nat) (a : list nat) =>
      match a with [] => v | _ => [x] end) v []
  end.

Definition t : nat := List.length (f (L (K [1]))).
End PendingFoldIdentitySelfMove.

Crane Extraction "pending_fold_identity_self_move" PendingFoldIdentitySelfMove.
