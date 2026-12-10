(** Crane bug: [twice] given a local fix over a [string -> string]
    accumulator whose recursive call passes a [match] between a lambda and
    the partial application [nth_or [] 0] fails the IR check: "coercion
    position: a coercion in ... is lowered against fn(string)->string, the
    plan's position is string".  The C++ Crane prints without the check
    compiles and runs ([t = 0]).  Needs [string]: with [nat -> nat] it
    passes; without the inner [match], or with [acc] in place of
    [nth_or [] 0], it passes.  The family of
    [local_fix_partial_flat_closure] and
    [if_scrutinee_partial_closure_typed_fit].
    Found by cranefuzz (round 47, FZ_SEP FZ_GMP mode, seed 47008; neither
    is needed).
    Expected: extraction passes [CRANE_CHECK_IR] and [t = 0]. *)
From Crane Require Import Mapping.NatInt Mapping.Std.
From Crane Require Extraction.
From Corelib Require Import PrimString.
From Stdlib Require Import List Uint63.
Import ListNotations.

Module LocalFixMatchPartialCoercionPosition.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).
Definition nth_or {A : Type} (l : list A) (n : nat) (d : A) : A := nth n l d.

Definition s : string :=
  twice (let fix go (l : list bool) (acc : string -> string) {struct l} : string -> string :=
           match l with
           | [] => fun _ => ""%pstring
           | _ :: r => go r (match r with [] => fun _ => ""%pstring | _ :: _ => nth_or [] 0 end)
           end in go [true; false] (fun _ => "a"%pstring)) "b"%pstring.

Definition t : nat := Uint63.to_nat (PrimString.length s).
End LocalFixMatchPartialCoercionPosition.

Crane Extraction "local_fix_match_partial_coercion_position" LocalFixMatchPartialCoercionPosition.
