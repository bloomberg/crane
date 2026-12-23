(** Of the mutual [oa] and [ob] under [Loopify], [oa] folds over a [list b]
    calling [ob], and over a [list a] calling itself: its machine takes in the
    second fold, which calls back into it, and leaves the first, which calls
    a function of its own.
    Found by cranefuzz (FZ_ADT).
    Expected: extracts under [CRANE_CHECK_IR]; [t = 11]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Module LoopifyMutualFoldResumePlan.
Inductive a : Type := A0 : list b -> a | A1 : list a -> a
with b : Type := B1 : a -> b.

Fixpoint oa (t : a) : nat :=
  match t with
  | A0 l => 6 + fold_left (fun (s : nat) (y : b) => s * 3 + ob y) l 1
  | A1 l => fold_left (fun (s : nat) (x : a) => s * 3 + oa x) l 1
  end
with ob (t : b) : nat := match t with B1 l => S (oa l) end.

Definition t : nat := oa (A0 [B1 (A1 [])]).
End LoopifyMutualFoldResumePlan.

Crane Extraction "loopify_mutual_fold_resume_plan" LoopifyMutualFoldResumePlan.
