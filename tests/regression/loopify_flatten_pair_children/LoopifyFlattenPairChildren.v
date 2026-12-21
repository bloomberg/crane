(** Loopify decline, found extracting qedb with [Set Crane Loopify]: its
    B+tree [flatten] ([Storage/BTree/Node.v]) recursed through a lambda
    mapped over a node's list of (child, separator) pairs, and Loopify gave
    up ([a self-call survived the transform]), an error under [Set Crane
    Loopify Strict].  [map pflatten] over plain children was reported
    loopified while its machine resumed with [cs->map(pflatten)], one C++
    stack level per tree level: the survivor check did not count the
    function named as a value.

    Fixed in three parts.  [Core_passes.Specialize.continuations] now
    specializes a call of a recursive function to a closure calling the
    loopified group -- a closed lambda, or a member named as a value,
    eta-expanded -- that it passes unchanged to itself: [map (fun cp => flatten (fst
    cp)) cs] becomes a local fixpoint calling [flatten] directly.  The
    recursion plan adopts that fixpoint although it yields [list (list
    nat)], not [list nat] ([Core_plan.Recursion.adopted]), and the frame
    machine keeps one result slot per type its entries return
    ([_result], [_result_map]): a return assigns its entry's slot, a resume
    reads the slot of the entry it called ([Control_to_cpp.Frame]).
    [flatten] and the traversal are one machine, with no C++ recursion; the
    test runs both shapes on trees 100000 deep.  Each shape is in a module
    of its own, where its function is not generated as a method: a
    method's machine adopts nothing, and its receiver, a pointer, could not
    point into a pair a frame holds.  And the survivor check
    counts a function of the group named as a value
    ([Control_to_cpp.Analysis.names_as_value]). *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module LoopifyFlattenPairChildren.

Module Pairs.

Inductive tree := Leaf : list nat -> tree | Node : list (tree * nat) -> tree -> tree.

Fixpoint flatten (t : tree) : list nat :=
  match t with
  | Leaf es => es
  | Node cs last => concat (map (fun cp => flatten (fst cp)) cs) ++ flatten last
  end.

Definition m : nat := length (flatten (Node [(Leaf [1; 2], 3); (Leaf [3], 4)] (Leaf [4]))).

End Pairs.

(** The same traversal with the function itself mapped over plain
    children. *)
Module Plain.

Inductive ptree := PLeaf : list nat -> ptree | PNode : list ptree -> ptree -> ptree.

Fixpoint pflatten (t : ptree) : list nat :=
  match t with
  | PLeaf es => es
  | PNode cs last => concat (map pflatten cs) ++ pflatten last
  end.

Definition pm : nat := length (pflatten (PNode [PLeaf [1; 2]; PLeaf [3]] (PLeaf [4]))).

End Plain.

End LoopifyFlattenPairChildren.

Set Crane Loopify.
Set Crane Loopify Strict.
Crane Extraction "loopify_flatten_pair_children" LoopifyFlattenPairChildren.
