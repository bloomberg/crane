(** Crane bug, under [Set Crane Loopify] and [CRANE_CHECK_IR]: extraction
    of [f] fails with
      Crane IR check (resume plan): the recursion plan and the finished body
      disagree on whether a statement resumes after a recursive call
    [f] is a constant of type [st nat], a function, whose body applies a
    local fixpoint that binds its recursive call by [let].  Taking the list
    as a parameter of [f], it passes.
    Without the check the value is right, but [go] is not made a loop
    ([Not_linearisable]) and recurs once per element.
    Found by cranefuzz (round 53, FZ_LIB mode, seed 53102).
    Expected: extracts; [t = 7]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.

Module LoopifyFunctionConstantResumePlan.
Definition st (A : Type) : Type := nat -> A * nat.
Definition sret {A : Type} (a : A) : st A := fun s => (a, s).
Definition pick {A : Type} (b : bool) (x y : A) : A := if b then x else y.

Definition f : st nat :=
  let fix go (l : list nat) (acc : st nat) {struct l} : st nat :=
    match l with
    | [] => sret 7
    | _ :: r => let rv := go r acc in pick false (sret 8) rv
    end
  in go [1; 2] (sret 7).

Definition t : nat := fst (f 3).
End LoopifyFunctionConstantResumePlan.

Crane Extraction "loopify_function_constant_resume_plan" LoopifyFunctionConstantResumePlan.
