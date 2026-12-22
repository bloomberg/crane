(** Crane bug: compile error, "'this' argument to member function 'v_mut'
    has type 'const b', but function is not marked const".  Under [Loopify],
    [ob] of a mutual pair takes [const b &t], and its body matches
    [t.v_mut()] as though it owned [t].  Without [B2]'s pair, whose [bool] is
    tested, it compiles.  Under [CRANE_CHECK_IR] extraction stops earlier, at
    the resume plan check, as in [loopify_mutual_fold_resume_plan].
    Found by cranefuzz round 55 (FZ_ADT).
    Expected: compiles; [t = 48]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Module LoopifyMutualMatchConstParam.
Inductive a : Type := A1 : option b -> a
with b : Type :=
| B0 : list a -> b
| B1 : b -> option b -> b
| B2 : nat * bool -> b.

Fixpoint oa (t : a) : nat :=
  match t with
  | A1 o => match o with Some w => S (ob w) | None => 0 end
  end
with ob (t : b) : nat :=
  match t with
  | B0 l => 2 + fold_left (fun (s : nat) (x : a) => s * 3 + oa x) l 1
  | B1 x o => ob x * 3 + match o with Some w => S (ob w) | None => 0 end
  | B2 p => let (n, z) := p in n * 5 + (if z then 1 else 0)
  end.

Definition t : nat := ob (B1 (B2 (3, true)) None).
End LoopifyMutualMatchConstParam.

Crane Extraction "loopify_mutual_match_const_param" LoopifyMutualMatchConstParam.
