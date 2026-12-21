(** [PrimString.length] of a local fix (over a string accumulator,
    inlined) whose accumulator argument is an [if] with a
    [PrimString.cat] branch: the coercion inside is lowered at the
    position the plan gives it, so extraction passes [CRANE_CHECK_IR]
    and [r = 0].  Found by cranefuzz (round 48, seed 48002). *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Corelib Require Import PrimString.
From Stdlib Require Import List Uint63.
Import ListNotations.

Module LocalFixConditionalCatCoercionPosition.
Definition f (b : bool) : int :=
  PrimString.length
    (let fix go (l : list bool) (acc : string) {struct l} : string :=
       match l with [] => ""%pstring | _ :: _ => ""%pstring end
     in go [] (if b then ""%pstring else PrimString.cat "a"%pstring "b"%pstring)).

Definition r : nat := Uint63.to_nat (f false).
End LocalFixConditionalCatCoercionPosition.

Crane Extraction "local_fix_conditional_cat_coercion_position" LocalFixConditionalCatCoercionPosition.
