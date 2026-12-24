(** A local fix over a function accumulator [(nat -> st nat) -> nat -> st nat],
    [st] an alias hiding an arrow, becomes a loop whose accumulator is the
    flat [crane::fn<st<uint64_t>(crane::fn<..>, uint64_t)>].  The new
    accumulator, a lambda under lets, takes its arguments as the parameter
    does; it was built curried and assigned as it was.  Found by cranefuzz
    (FZ_SEP).  [t = 7]. *)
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
