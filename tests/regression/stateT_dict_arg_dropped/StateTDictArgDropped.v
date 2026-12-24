(** A record with a field [S -> m (t * S)], [m] a type-constructor
    parameter: ExtLib's [stateT].  The struct declares [m] a plain
    [typename] given the carrier at the erased element, and the field reads
    it at its element, [crane::rebind_t<m, std::pair<t, S>>]: a lambda
    answering [itree E (nat * env)] builds it ([step]), and so do
    [Monad_stateT]'s [ret] and [bind], whose carrier passes the inner
    monad's at [crane::obj].
    Expected: [use 1] returns [Ret (1, 2)]. *)
From Crane Require Import Extraction.
From Crane Require Import Mapping.Std Monad.ITreeReified.
From ExtLib Require Import Structures.Monads Data.Monads.StateMonad.
From ITree Require Import ITree.
Import MonadNotation.
Open Scope monad_scope.

Variant FailE : Type -> Type := Throw : unit -> FailE void.

Definition env := nat.

Section S.
  Context {E} `{FailE -< E}.

  Definition step (n : nat) : stateT env (itree E) nat :=
    mkStateT (fun s => Ret (n, S s)).

  Definition twice (n : nat) : stateT env (itree E) nat :=
    bind (Monad := Monad_stateT env _) (step n) (fun a =>
    bind (Monad := Monad_stateT env _) (step a) (fun b => ret (Monad := Monad_stateT env _) b)).
End S.

Module StateTDictArgDropped.
  Definition use (n : nat) : itree FailE (nat * env) := runStateT (twice n) 0.
  Definition check (p : nat * env) : bool := Nat.eqb (fst p) 1 && Nat.eqb (snd p) 2.
End StateTDictArgDropped.
Crane Extraction "stateT_dict_arg_dropped" StateTDictArgDropped.
