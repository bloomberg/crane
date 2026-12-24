(** [id f x] (with [id] declared at [crane::obj]) as one branch of a match
    whose value is passed to the template function [psize].  The branch's
    value is recovered from the box at [ptree nat].  [e = 0].  Ephyra
    round 31. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module IdBranchBoxUnrecovered.

Inductive ptree (A : Type) : Type := PLeaf : ptree A | PNode : ptree A -> A -> ptree A -> ptree A.
Arguments PLeaf {A}.
Arguments PNode {A} _ _ _.
Fixpoint psize {A : Type} (t : ptree A) : nat :=
  match t with PLeaf => 0 | PNode l _ r => S (psize l + psize r) end.
Definition e : nat :=
  psize (match 9 with O => @PLeaf nat | S m => (id (fun _ : nat => @PLeaf nat)) m end).

End IdBranchBoxUnrecovered.

Crane Extraction "id_branch_box_unrecovered" IdBranchBoxUnrecovered.
