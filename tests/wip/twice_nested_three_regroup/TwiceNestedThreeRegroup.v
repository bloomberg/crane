(** Crane bug: compile error ("no matching function for call to object
    of type"), and with [CRANE_CHECK_IR] an IR check failure at extraction
    (typed fit: argument, regroup: a closure put in a function's slot).
    [twice] of [twice] of [twice], over function transformers: the
    instantiation is written curried,
      fn<fn<uint64_t(uint64_t)>(fn<uint64_t(uint64_t)>)>
    and the innermost step's lambda takes the parameter [g] at the grouping
    that takes the function and its argument at once,
      fn<uint64_t(fn<uint64_t(uint64_t)>, uint64_t)>
    Two levels compile.
    Family of [twice_curried_slot_flat_args].
    Found by cranefuzz (round 52, FZ_STRS mode, seed 52005),
    where the steps ignore their arguments and only the IR check fails;
    here they use them, and the C++ does not compile.
    Expected: compiles; [t = 8]. *)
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
