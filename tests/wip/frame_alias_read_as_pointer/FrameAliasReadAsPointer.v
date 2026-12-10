(** Crane bug: a function with two non-tail self-calls on the same child,
    the second's argument a match on that child, is lowered (no flags
    needed) to a frame machine whose resume frame rebinds the child as a
    reference, [const tree &l = *l_ptr;], while the argument still reads
    it as a pointer, [l->v()]: "member reference type 'const tree' is not
    a pointer".  Only when the module also declares a nested inductive
    ([rose] over [list rose]); without it [g] is lowered differently and
    compiles.  Present before 2cfb667d6/6650f8a47 (checked at c268e9780).
    Found by cranefuzz (round 45, FZ_FUN_POLY=0, seed 45006).
    Expected: compiles; [g sample 5 = 8], [g (Node Leaf 0 Leaf) 5 = 2]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
From Stdlib Require Import List.

Module FrameAliasReadAsPointer.
Inductive tree : Type := Leaf : tree | Node : tree -> nat -> tree -> tree.
Inductive rose : Type := RNode : nat -> list rose -> rose.

Fixpoint g (t : tree) (a : nat) : nat :=
  match t with
  | Leaf => a + 1
  | Node l _ _ => g l 0 + g l (match l with Leaf => 0 | Node _ _ _ => a end)
  end.

Definition sample : tree := Node (Node (Node Leaf 1 Leaf) 2 Leaf) 3 Leaf.
Definition r1 : nat := g sample 5.
Definition r2 : nat := g (Node Leaf 0 Leaf) 5.
End FrameAliasReadAsPointer.

Crane Extraction "frame_alias_read_as_pointer" FrameAliasReadAsPointer.
