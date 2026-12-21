(** Loopify decline, found extracting qedb with [Set Crane Loopify]
    after the [loopify_result_bind] fix: its frontend's [value_to_ir] and
    [cond_to_ir] ([Cli/Translate.v]) are mutually recursive and recurse
    inside an option-like bind.  The continuations pass unfolded [bind] in
    both members, but [test], unable to enter [ev] (they yield different
    types), took a copy of [ev]'s body as a match's scrutinee, with [test c]
    in one of its branches.  Copying what follows that match into its
    branches would have added 57 nodes, over Normalize's budget of 32, so
    the match ran in a lambda and the call stayed inside it:
    [loopify: cannot linearise test (a self-call survived the transform)].
    The budget is now 64, and [ev] and [test] both loopify. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.

Module LoopifyMutualBind.

Inductive expr := Lit : nat -> expr | Add : expr -> expr -> expr | If : expr -> expr -> expr -> expr | Bad : expr.

Definition bind {A B} (r : option A) (k : A -> option B) : option B :=
  match r with Some a => k a | None => None end.
Fixpoint ev (e : expr) : option nat :=
  match e with
  | Lit n => Some n
  | Add a b => bind (ev a) (fun x => bind (ev b) (fun y => Some (x + y)))
  | If c a b => bind (test c) (fun t => if t then ev a else ev b)
  | Bad => None
  end
with test (e : expr) : option bool :=
  match e with
  | Lit n => Some (Nat.eqb n 0)
  | Add a b => bind (ev a) (fun x => bind (test b) (fun t => Some (andb t (Nat.eqb x 0))))
  | _ => Some false
  end.
Definition m : option nat := ev (Add (Lit 1) (If (Lit 0) (Lit 2) (Lit 3))).
End LoopifyMutualBind.
Set Crane Loopify.
Set Crane Loopify Strict.
Crane Extraction "loopify_mutual_bind" LoopifyMutualBind.
