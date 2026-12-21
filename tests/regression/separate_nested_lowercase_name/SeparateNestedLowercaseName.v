(** Crane bug, found by qedb: an inductive [q] nested in itself through a
    record whose field is a list of another parametric inductive [f_ q].
    In a separate extraction the parametric inductive's struct is named
    [F_], but [Q]'s destructor (the loop that releases children) spelled
    it [f_]: "use of undeclared identifier 'f_'".  The inductive head of a
    local inductive ignored cross-file qualification, which capitalises
    it everywhere else; it now spells it [F_] too. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import Lists.List.

Inductive f_ (A : Type) := FLeaf : f_ A | FNode : A -> f_ A.
Arguments FLeaf {A}. Arguments FNode {A}.
Record r_ (A : Type) := { r_items : list (f_ A) }.
Inductive q := QNode : r_ q -> q.

Definition count (x : q) : nat := match x with QNode r => length (r_items _ r) end.

Crane Separate Extraction count.
