From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
Inductive d : Type := D : nat -> d | E : bool -> d.
Definition low (x : d) : nat := match x with D n => n | E _ => 0 end.
