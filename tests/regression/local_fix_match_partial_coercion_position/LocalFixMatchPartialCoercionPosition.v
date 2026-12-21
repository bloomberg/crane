(** Regression: [twice] given a local fix over a [string -> string]
    accumulator whose recursive call passes a [match] between a lambda and
    the partial application [nth_or [] 0].  Lowering generates an argument
    of a local function's call under the parameter's type
    ([fn(string)->string]), the position plan under the return type in
    force ([string]), so the two disagreed on the coercion in the match's
    branch (IR check: coercion position).  The position plan now walks a
    local call's arguments as lowering does, and [t = 0].
    Found by cranefuzz (round 47, FZ_SEP FZ_GMP mode, seed 47008). *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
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
