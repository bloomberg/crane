(** Which unit initialises a value, under [Crane Separate Extraction].

    [answer]'s initialiser calls [total], whose body, in another unit's
    implementation file, reads [table], a value of a third.  C++ does not
    order the initialisation of different units, and this one is linked
    first: [table] has to stay defined in its header, and this unit has to
    include that header, though neither it nor [total]'s declaration names
    it.  No initialiser reads [late] or [answer], so their own units define
    them and their headers declare them [extern]; and [total]'s header does
    not include [table]'s, which only the body names. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From CraneTestsRegression.sep_ext_initialisation_order Require Import SepExtInitOrderLookup.

Definition answer : nat := total 1.
Definition on_demand (n : nat) : nat := late_total n + answer.

Crane Separate Extraction answer on_demand.
