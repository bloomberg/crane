(** [twice] of [twice] of [twice], over function transformers.  The
    innermost [twice] is instantiated at [A := G -> G], [G := F -> F],
    written curried at every level,
      fn<fn<F(F)>(fn<F(F)>)>,  F = fn<uint64_t(uint64_t)>
    and the innermost step's parameter [g : A] is declared at that same
    grouping all the way down, not re-curried at its outer arrow alone
    (which left each [G] in it flat, fn<uint64_t(F, uint64_t)>).
    Family of [twice_curried_slot_flat_args].
    Found by cranefuzz (round 52, FZ_STRS mode, seed 52005).
    Expected: [t = 8]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.

Module TwiceNestedThreeRegroup.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).

Notation F := (nat -> nat).
Notation G := (F -> F).

Definition t : nat :=
  twice
    (twice
       (twice (fun (g : G -> G) (h : G) (f : F) (x : nat) => g h f x)
              (fun (h : G) (f : F) (x : nat) => h f x))
       (fun (f : F) (x : nat) => S (f x)))
    (fun x => x * 2) 3.
End TwiceNestedThreeRegroup.

Crane Extraction "twice_nested_three_regroup" TwiceNestedThreeRegroup.
