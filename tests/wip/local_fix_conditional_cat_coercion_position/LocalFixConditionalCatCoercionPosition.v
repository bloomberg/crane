(** Crane bug: [PrimString.length] of a local fix (over a string
    accumulator, inlined) whose accumulator argument is an [if] with a
    [PrimString.cat] branch fails the IR check: "coercion position: a
    coercion in ... is lowered against string, the plan's position is
    none".  The C++ Crane prints without the check is right ([r = 0]).
    The [if] between two literals, the [cat] alone, or the fix's result
    used directly (without [length]) pass.
    Found by cranefuzz (round 48, FZ_GMP SAN mode, seed 48002; not
    specific to GMP).
    Expected: extraction passes [CRANE_CHECK_IR] and [r = 0]. *)
From Crane Require Import Mapping.NatInt Mapping.Std.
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
