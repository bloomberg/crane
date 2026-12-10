(** Crane bug: under Crane Separate Extraction, a type class method called
    at a concrete instance inside a Module is spelled as a member of a
    temporary, [mon_bool()::mop(false, true)], which does not parse
    ("expected ')'"); Crane Extraction into one file writes
    [mon_bool::mop(false, true)].  Pre-existing.
    Found by cranefuzz (round 46, new FZ_SEP mode, through the generator's
    Mon class and mconcat).
    Expected: compiles; [r = 1]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.

Module SepMon.
Class Mon (A : Type) := { munit : A; mop : A -> A -> A }.
#[global] Instance mon_bool : Mon bool := { munit := false; mop := orb }.

Definition r : nat := if mop false true then 1 else 0.
End SepMon.

Crane Separate Extraction SepMon.
