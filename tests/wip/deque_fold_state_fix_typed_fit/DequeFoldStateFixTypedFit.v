(** Crane bug, under [CRANE_CHECK_IR] only: extraction fails with
      Crane IR check (typed fit): a value of type st<nat> put in a slot of
      type prod<nat, nat> (destination, unrelated)
    A [fold_right] whose accumulator is a state computation, [st nat], is
    applied to a state where it is written; the step is a local fixpoint over
    a list of strings that returns functions into [st nat].  It takes all of
    these: with a list of [nat], with [st nat] written out as
    [nat -> nat * nat], or without [Mapping.DequeList], it passes.  Without
    the check the C++ is right.
    Found by cranefuzz (round 52, FZ_DEQUE mode, seed 52101).
    Expected: extracts; [t = 3]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std Mapping.DequeList.
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module DequeFoldStateFixTypedFit.
Definition st (A : Type) : Type := nat -> A * nat.
Definition sret {A : Type} (a : A) : st A := fun s => (a, s).

Definition t : nat :=
  (fun w : st nat => snd (w 3))
    (fold_right
       (fun (e : nat) (a : st nat) =>
          (let fix go (l : list PrimString.string) (acc : nat -> st nat)
               {struct l} : nat -> st nat :=
             match l with
             | [] => fun _ => a
             | _ :: _ => acc
             end
           in go ["x"%pstring] (fun _ => a)) 0)
       (sret 2) [1]).
End DequeFoldStateFixTypedFit.

Crane Extraction "deque_fold_state_fix_typed_fit" DequeFoldStateFixTypedFit.
