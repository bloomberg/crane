(** The recursor of [w], a parametric type with a field that is a function into
    [w] itself, is a member function: under [CRANE_CHECK_IR] a binder of it
    and its plan's agree, whether or not its variables are named.
    Found by cranefuzz.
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
