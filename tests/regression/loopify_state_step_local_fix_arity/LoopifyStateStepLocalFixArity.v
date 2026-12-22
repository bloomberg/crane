(** Under [Loopify], [f] calls itself after a bind of a state monad whose
    first step returns a local fixpoint's result as the state.  The bind is
    unfolded, and the fixpoint keeps the parameter it does not read, which
    its type counts and every call passes.
    Expected: [t = 2]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Module LoopifyStateStepLocalFixArity.
Definition St (Z A : Type) : Type := Z -> A * Z.
Definition bind {Z A B : Type} (m : St Z A) (f : A -> St Z B) : St Z B :=
  fun z => let (a, z1) := m z in f a z1.

Fixpoint f (t : nat) : nat :=
  match t with
  | O => 0
  | S u =>
    fst (bind
      (fun z : list nat =>
        (true,
         (fix go (l a : list nat) {struct l} : list nat :=
            match l with [] => z | x :: r => go r [] end) z z))
      (fun (v : bool) (w : list nat) => (f u + 1, w)) [])
  end.

Definition t : nat := f 2.
End LoopifyStateStepLocalFixArity.

Crane Extraction "loopify_state_step_local_fix_arity" LoopifyStateStepLocalFixArity.
