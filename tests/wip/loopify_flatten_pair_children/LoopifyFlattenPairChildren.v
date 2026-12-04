(** Loopify decline, found extracting qedb with [Set Crane Loopify]: its
    B+tree [flatten] ([Storage/BTree/Node.v]) recurses through a lambda
    mapped over a node's list of (child, separator) pairs, and Loopify gives
    up: [loopify: cannot linearise flatten (a self-call survived the
    transform)], an error here under [Set Crane Loopify Strict].  With
    [map flatten] over a plain [list tree] it loopifies.  Expected: the
    extraction loopifies [flatten], and [m = 4].  Present at fc591f524. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module LoopifyFlattenPairChildren.

Inductive tree := Leaf : list nat -> tree | Node : list (tree * nat) -> tree -> tree.

Fixpoint flatten (t : tree) : list nat :=
  match t with
  | Leaf es => es
  | Node cs last => concat (map (fun cp => flatten (fst cp)) cs) ++ flatten last
  end.

Definition m : nat := length (flatten (Node [(Leaf [1; 2], 3); (Leaf [3], 4)] (Leaf [4]))).

End LoopifyFlattenPairChildren.

Set Crane Loopify.
Set Crane Loopify Strict.
Crane Extraction "loopify_flatten_pair_children" LoopifyFlattenPairChildren.
