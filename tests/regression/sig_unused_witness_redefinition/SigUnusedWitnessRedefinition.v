(** Ephyra round 41: matches on one [sig] whose
    witness is unread, in two sibling [let]s.  Each match binds the witness
    by reference under a fallback name, and the two [let]s are lowered into
    one scope: [const uint64_t &_x0 = h;] was declared twice (clang:
    redefinition of '_x0').  A lone branch of a mapping's match is now its
    statements, which declare only the binders it reads.  Expected: [t = 7]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Module SigUnusedWitnessRedefinition.
Definition f (h : {x : nat | True}) : nat :=
  let a := match h with exist _ x _ => match h with exist _ y _ => 3 end end in
  let b := match h with exist _ z _ => 4 end in
  a + b.
Definition t : nat := f (exist _ 1 I).
End SigUnusedWitnessRedefinition.
Crane Extraction "sig_unused_witness_redefinition" SigUnusedWitnessRedefinition.
