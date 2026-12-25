(** The values [SepExtInitOrderLookup]'s functions read; see
    [SepExtInitialisationOrder]. *)
From Stdlib Require Import List.
Import ListNotations.

Definition table : list nat := [3; 4; 5].
Definition late : list nat := [7; 8].
