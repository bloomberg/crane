(** The recursive call of [f] is bound to [v] and folded over a constant
    empty list, which leaves [v]: nothing is done after the call, so the
    loop counts no pending work and returns the base case's value.  The type
    [e] comes first so that [f] is a member function of [d].
    Expected: [t = 1]. *)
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
