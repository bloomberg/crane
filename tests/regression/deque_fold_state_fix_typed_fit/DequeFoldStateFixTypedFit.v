(** A [fold_right] whose accumulator is a state computation, [st nat] with
    [st A := nat -> A * nat], is applied to a state where it is written; the
    step calls a local fixpoint over a list of strings, under
    [Mapping.DequeList], returning [nat -> st nat] and given that [nat] too,
    so its body, eta-expanded, applies a match to it.  The match, in callee position, is
    written under the type of the function it yields, [nat -> st nat], not
    under the return type in force: a branch's lambda [fun _ => a] returns
    [a], an [st nat], not a [nat * nat].  Extracts under [CRANE_CHECK_IR];
    [t = 3].
    Found by cranefuzz (round 52, FZ_DEQUE mode, seed 52101). *)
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
