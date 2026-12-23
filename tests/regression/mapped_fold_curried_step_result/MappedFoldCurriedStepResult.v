(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A fold mapped inline ([Mapping.DequeList]) whose accumulator is a function
    [twice] takes curried: the step states its result, the accumulator, at
    the grouping its body is written at.
    Found by cranefuzz (FZ_FUN_POLY).
    Expected: compiles; [t1 = 73], [t2 = 5]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std Mapping.DequeList.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module MappedFoldCurriedStepResult.

Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).

(** The step answers a new function. *)
Definition shifted : nat -> option nat :=
  twice (fold_left
    (fun (acc : (nat -> option nat) -> (nat -> option nat)) (e : nat) => fun g => fun n => acc g (n * 2 + e))
    [1; 2] (fun g => g)) (fun n => Some n).

(** The step answers its accumulator. *)
Definition kept : nat -> option nat :=
  twice (fold_left (fun (acc : (nat -> option nat) -> (nat -> option nat)) (e : nat) => acc)
    [1; 2] (fun g n => g (n + 1))) (fun n => Some n).

Definition get (o : option nat) : nat := match o with Some n => n | None => 0 end.

Definition t1 : nat := get (shifted 3).
Definition t2 : nat := get (kept 3).

End MappedFoldCurriedStepResult.

Crane Extraction "mapped_fold_curried_step_result" MappedFoldCurriedStepResult.
