(** Crane bug: compile error, "type 'const List<uint64_t>' does not provide a
    call operator".  Under [Loopify], [f] calls itself after a bind of a state
    monad whose first step returns a local fixpoint's result as the state.
    Once the bind is unfolded, the fixpoint is given one argument too many: its
    result is taken for a function, and the list [z] is called:
      auto go = [=](List<uint64_t> l, List<uint64_t> x) { .. return z(x); };
    Without [Loopify], or when [f] does not call itself, it compiles.
    Found by cranefuzz round 56 (FZ_MORE).
    Expected: compiles; [t = 2]. *)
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
