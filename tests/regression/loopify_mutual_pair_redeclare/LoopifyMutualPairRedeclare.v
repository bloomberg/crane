(** From qedb, with [Set Crane Loopify]: [walk_tag] splices [walk]'s body
    in as the value [let (w, s3)] destructures, and Normalize copied that
    destructuring into each branch of the spliced match.  It went in after
    the branch's lets but not through its one-branch matches, so in the
    [Wrap] branch the whole [let (x0, s3) := walk_tag g s2 in let (y, s4) :=
    walk_tag g s3 in (x0 + y, s4)] became the value of a temporary.  The
    temporary was declared before the first call's frame and assigned after
    the second, and its value's binders shared the block of [w] and [s3]:
    the C++ read an undeclared [_tmp9] and declared [s4] twice.  The copy now
    goes through one-branch matches as through lets, after the last call,
    and [walk (Wrap (Tag (Leaf 1) (Leaf 2))) 0] is [(10, 8)]. *)
From Stdlib Require Import Nat List.
Import ListNotations.

Module LoopifyMutualPairRedeclare.

Inductive tree :=
| Leaf : nat -> tree
| Node : list tree -> tree
| Wrap : tag -> tree
with tag :=
| Tag : tree -> tree -> tag.

Fixpoint map_st {A B : Type} (f : A -> nat -> B * nat) (l : list A) (s : nat) : list B * nat :=
  match l with
  | [] => ([], s)
  | x :: xs => let (y, s1) := f x s in let (ys, s2) := map_st f xs s1 in (y :: ys, s2)
  end.

Fixpoint walk (t : tree) (s : nat) : nat * nat :=
  match t with
  | Leaf n => (n, S s)
  | Node ts => let (xs, s1) := map_st walk ts s in (length xs, s1)
  | Wrap g =>
      let (x, s1) := walk_tag g s in
      let (y, s2) := walk_tag g s1 in
      (x + y, s2)
  end
with walk_tag (g : tag) (s : nat) : nat * nat :=
  match g with
  | Tag a b =>
      let (x, s1) := walk a s in
      let (ys, s2) := map_st (fun t s0 => let (z, t1) := walk t s0 in (S z, t1)) [a; b] s1 in
      let (w, s3) := walk b s2 in
      (x + length ys + w, s3)
  end.

End LoopifyMutualPairRedeclare.

Require Crane.Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
Set Crane Loopify.
Crane Extraction "loopify_mutual_pair_redeclare" LoopifyMutualPairRedeclare.
