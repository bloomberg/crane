(** Found by cranefuzz (round 49, FZ_X=0 modes, seeds 49010 and 49011).  A
    local fixpoint whose result is [(nat -> bool) -> nat -> bool], applied
    to fewer arguments than it takes and passed to [twice (fun f => f)]
    inside another [twice] at [nat -> bool].  The C++ was right, but the
    typed-fit check under CRANE_CHECK_IR failed with "argument, regroup":
    the IIFE holding the fixpoint was typed at its Core type, flattened to
    [fn(fn(nat)->bool, nat)->bool], while what it returns is the closure
    over the remaining parameters grouped as the curried slot,
    [fn(fn(nat)->bool)->fn(nat)->bool].  Expected: extracts; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module LocalFixFunctionResultNestedTwiceTypedFit.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).

Definition t : nat :=
  if twice
       (twice (fun f => f)
          (let fix go (l : list nat) : (nat -> bool) -> nat -> bool :=
             match l with [] => fun f => f | _ :: r => go r end in go []))
       (fun _ => true) 5
  then 1 else 2.
End LocalFixFunctionResultNestedTwiceTypedFit.

Crane Extraction "local_fix_function_result_nested_twice_typed_fit" LocalFixFunctionResultNestedTwiceTypedFit.
