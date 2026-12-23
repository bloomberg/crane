(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A call at a function type whose result is applied to fewer arguments than
    the closure it answers takes at once: the closure over the rest is
    grouped as the position takes it, and the call evaluated once.
    Next to [function_instance_hd_result_applied].
    Expected: compiles; [t1 = 194], [t2 = 58], [t3 = 49045], [t4 = 36]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module FunctionInstanceResultAppliedPartly.

Definition ap {A : Type} (a : A) (f : A -> A) : A := f a.

Definition h {A : Type} (l : list A) (d : A) : A :=
  match l with x :: _ => x | [] => d end.

Definition from_opt {A : Type} (o : option A) (d : A) : A :=
  match o with Some x => x | None => d end.

(** One argument of the three the closure takes. *)
Definition one (b : nat) : nat -> nat :=
  ap (A := nat -> nat) (fun n => n * 10 + b)
    (h [fun (y : (nat -> nat) -> (nat -> nat)) (k : nat -> nat) (n : nat) => y k (n + 1)] (fun y => y)
      (fun k n => k (n * 2) + k n)).

(** The argument another such call. *)
Definition nested (b : nat) : nat -> nat :=
  ap (A := nat -> nat) (fun n => n * 10 + b)
    (h [fun y : (nat -> nat) -> (nat -> nat) => y] (fun y => y) (h [] (fun k n => S (k n)))).

(** Bound, and applied twice after. *)
Definition bound (b : nat) : nat :=
  let f := h [fun (y : (nat -> nat) -> (nat -> nat)) (k : nat -> nat) (n : nat) => y (y k) n] (fun y => y)
    (fun k n => k n * 2 + b) in
  f (fun n => n + 3) 4 * 1000 + f S 5.

(** Elements under an option, two in a list. *)
Definition elements (b : nat) : nat -> nat :=
  ap (A := (nat -> nat) -> (nat -> nat)) (fun k => k)
    (from_opt (Some (nth 1 [fun y : (nat -> nat) -> (nat -> nat) => y; fun y k n => y k n * 3] (fun y => y)))
      (fun y => y)) (fun n => n + b).

Definition t1 : nat := one 7 5.
Definition t2 : nat := nested 7 5.
Definition t3 : nat := bound 7.
Definition t4 : nat := elements 7 5.

End FunctionInstanceResultAppliedPartly.

Crane Extraction "function_instance_result_applied_partly" FunctionInstanceResultAppliedPartly.
