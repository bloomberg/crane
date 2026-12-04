(** Loopify decline, found extracting qedb with [Set Crane Loopify]: its
    B+tree [flatten] ([Storage/BTree/Node.v]) recurses through a lambda
    mapped over a node's list of (child, separator) pairs, and Loopify gives
    up: [loopify: cannot linearise flatten (a self-call survived the
    transform)], an error here under [Set Crane Loopify Strict].
    Expected: the extraction loopifies [flatten], and [m = 4].  Present at
    fc591f524.

    [map flatten] over a plain [list tree] is not loopified either: the
    machine resumes with [cs->map(flatten)], which still recurses on the
    C++ stack through [map], one level per tree level.  It passes the
    postcondition only because a self-reference passed as a value is not a
    call the survivor check counts.  The lambda here is a call, so it is
    counted.

    What a real loop needs: [map] specialized to the lambda as a local
    fixpoint of [flatten] ([Core_passes.Specialize.specialize] already
    builds one, for a definition whose whole body is the call), adopted as
    a second entry of [flatten]'s machine.  Written so by hand, that local
    fixpoint is still declined ("it is inside the local fixpoint go ...,
    which needs a second machine entry"): it yields [list (list nat)], not
    [list nat], and a machine has one [_result], so the recursion plan
    ([Core_plan.Recursion.analyze], [adopted] requires [yields_alike]),
    ControlIR ([Core_to_control.Lower_control.lower]) and the frame
    machine ([Control_to_cpp.Frame.Adopted.ret]) adopt only a fixpoint
    yielding the function's type.  Fixing this needs a machine with one
    result slot per entry type (returns in an entry's handler assign its
    slot, a resume reads the slot of the entry it called), then the
    specialization above under Loopify. *)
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
