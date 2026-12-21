(** Crane bug: [nth_or nil], a global applied to one of its three
    arguments, mapped over a list whose element type the context fixes as
    [nat -> (nat -> bool) -> (nat -> bool)] (the result goes through [hd]
    to [twice]).  [map]'s element type is spelled curried,
    [crane::fn<crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>], but
    the eta-expansion of the partial application returns a closure of
    [_x0] taking the two remaining arguments flat ([_x1, _x2]), so
    [map]'s [is_invocable_r] constraint fails: "no matching member
    function for call to 'map'".  The IR check does not flag it.  The same
    eta-expansion with one missing argument, [hd_or (nth_or nil 0) []]
    given to [twice], gives correct C++ but trips the IR check
    ("argument, regroup").
    Found by cranefuzz (round 49, FZ_GMP mode, seed 49001, and the IR
    variant in FZ_X=0, seed 49009; not GMP-specific).
    Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module PartialGlobalFunctionResultFlat.
Definition nth_or {A : Type} (l : list A) (n : nat) (d : A) : A := nth n l d.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).

Definition t : nat :=
  if twice (hd (fun f => f) (map (nth_or (@nil (nat -> bool))) [0]))
       (fun _ => true) 5
  then 1 else 2.

Definition hd_or {A : Type} (d : A) (l : list A) : A :=
  match l with [] => d | x :: _ => x end.

Definition t2 : nat :=
  if twice (hd_or (nth_or (@nil (nat -> bool)) 0) []) (fun _ => true) 5
  then 1 else 2.
End PartialGlobalFunctionResultFlat.

Crane Extraction "partial_global_function_result_flat" PartialGlobalFunctionResultFlat.
