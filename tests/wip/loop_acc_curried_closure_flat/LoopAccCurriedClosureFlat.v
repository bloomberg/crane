(** Crane bug: a local fix over a function accumulator
    [(nat -> st nat) -> nat -> st nat] ([st] an alias hiding an arrow)
    becomes a loop whose accumulator is the flat
    [crane::fn<st<uint64_t>(crane::fn<..>, uint64_t)>].  The new
    accumulator [let cf := .. in let cg := .. in fun c => cf (cg c)] is
    built curried ([c] returning a closure of [_pa0]) and assigned without
    regrouping: "no viable overloaded '='".  A plain lambda accumulator,
    [acc] passed through, or the arrows written without the alias,
    compile; so does the fix applied to a parameter rather than to a
    lambda.  Family of [local_fix_partial_flat_closure] (a missing
    regroup), at the loop's accumulator assignment.
    Found by cranefuzz (round 48, FZ_SEP mode, seed 48005; not specific to
    separate extraction).
    Expected: compiles; [t = 7]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module LoopAccCurriedClosureFlat.
Definition st (A : Type) : Type := nat -> A * nat.
Definition sret {A : Type} (a : A) : st A := fun s => (a, s).
Record r3 : Type := mkr3 { ra : nat; rb : list nat; rc : bool }.

Definition f : nat -> st nat :=
  (let fix go (l : list nat) (acc : (nat -> st nat) -> nat -> st nat) {struct l}
       : (nat -> st nat) -> nat -> st nat :=
     match l with
     | [] => acc
     | _ :: r =>
         go r (let cf := fun _ : r3 => fun _ : nat => sret 0 in
               let cg := fun _ : nat -> st nat => mkr3 0 [] true in
               fun c => cf (cg c))
     end in go [] (fun _ _ => sret 0)) (fun _ => sret 0).

Definition t : nat := snd (f 3 7) + fst (f 3 7).
End LoopAccCurriedClosureFlat.

Crane Extraction "loop_acc_curried_closure_flat" LoopAccCurriedClosureFlat.
