(** Crane bug, under [CRANE_CHECK_IR] only: extraction fails with
      Crane IR check (variable read binder type): a read for declared domain
      in ...w_rect
    The recursor of [w], a parametric type with a field that is a function
    into [w] itself: lowering's binder names the type variable [T1], the
    plan's [T1:A].  The type [e] must come first: without it, or with [w] not
    parametric, the check accepts.  The C++ is right without the check.
    Next to [curried_read_binder_type], where the two are grouped
    differently.
    Found by cranefuzz round 55 (FZ_ADT).
    Expected: extracts; [t = 6]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module ParametricFunctionFieldBinderType.
Inductive e : Type := E : e | F : e -> e.

Inductive w (A : Type) : Type :=
| Stop : A -> w A
| Ask : nat -> (nat -> w A) -> w A.
Arguments Stop {A}.
Arguments Ask {A}.

Fixpoint run (l : list nat) (t : w nat) : nat :=
  match t with
  | Stop a => a
  | Ask n k => match l with [] => 0 | x :: r => run r (k (n + x)) end
  end.

Definition t : nat := run [3] (Ask 2 (fun x => Stop (S x))).
End ParametricFunctionFieldBinderType.

Crane Extraction "parametric_function_field_binder_type" ParametricFunctionFieldBinderType.
