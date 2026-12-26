From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

(* Mutual fixpoints over a section variable, only one of which is called from
   outside: the closure the call goes through must not refer to closures the
   other's has taken by move. *)
Module SectionMutualFix.

Record env := { names : list nat; more : list nat }.

Inductive tree := Leaf (n : nat) | Node (fs : list tree) (f : forest)
with forest := FNil | FCons (t : tree) (f : forest).

Section Walk.
Variable e : env.

Fixpoint tree_sum (b : bool) (acc : list nat) (t : tree) {struct t} : list nat :=
  match t with
  | Leaf n => names e ++ acc
  | Node fs f => concat (map (fun t' => tree_sum b (more e ++ acc) t') fs) ++ forest_sum acc f
  end
with forest_sum (acc : list nat) (f : forest) {struct f} : list nat :=
  match f with
  | FNil => names e
  | FCons t tl => concat (map (fun x => x :: more e) (tree_sum true acc t)) ++ forest_sum acc tl
  end.
End Walk.

Definition go (e : env) (t : tree) : list nat := tree_sum e false [] t.

Definition sample : env := {| names := [1; 2]; more := [3; 4] |}.
Definition leaf : list nat := go sample (Leaf 0).
Definition node : list nat := go sample (Node [Leaf 0] (FCons (Leaf 0) FNil)).

Example leaf_value : leaf = [1; 2].
Proof. reflexivity. Qed.
Example node_value : node = [1; 2; 3; 4; 1; 3; 4; 2; 3; 4; 1; 2].
Proof. reflexivity. Qed.

End SectionMutualFix.

Crane Extraction "section_mutual_fix" SectionMutualFix.
