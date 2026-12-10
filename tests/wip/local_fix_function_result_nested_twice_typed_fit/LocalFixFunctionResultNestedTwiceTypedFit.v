(** Crane bug (CRANE_CHECK_IR only; the C++ is right): a local fixpoint
    whose result is [(nat -> bool) -> nat -> bool], passed to
    [twice (fun f => f)] inside another [twice] at [nat -> bool].  The
    typed-fit check reports "argument, regroup": the value is typed flat,
    [fn(fn(nat)->bool, nat)->bool], against the curried slot
    [fn(fn(nat)->bool)->fn(nat)->bool].  A plain lambda or a global call
    in the fixpoint's place, or a single [twice], extracts cleanly.
    Found by cranefuzz (round 49, FZ_X=0 modes, seeds 49010 and 49011).
    Expected: extracts; [t = 1]. *)
From Crane Require Import Mapping.NatInt.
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
