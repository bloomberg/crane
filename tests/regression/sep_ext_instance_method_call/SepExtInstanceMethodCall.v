(** Under Crane Separate Extraction, a type class method called at a
    concrete instance inside a Module was spelled as a member of a
    temporary, [mon_bool()::mop(false, true)], which does not parse: the
    whole-program pre-scan registered every non-function value in a struct
    as a static accessor, the instance among them, though an instance is
    written as a struct.  The pre-scan now leaves instances out, and the call
    is [mon_bool::mop(false, true)].
    Found by cranefuzz (round 46, FZ_SEP mode, through the generator's Mon
    class and mconcat).
    Expected: compiles; [r = 1]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.

Module SepMon.
Class Mon (A : Type) := { munit : A; mop : A -> A -> A }.
#[global] Instance mon_bool : Mon bool := { munit := false; mop := orb }.

Definition r : nat := if mop false true then 1 else 0.
End SepMon.

Crane Separate Extraction SepMon.
