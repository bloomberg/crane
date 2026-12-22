(** Crane bug, under [CRANE_CHECK_IR] only: extraction of the mutual [oa]
    and [ob] fails with
      Crane IR check (resume plan): the recursion plan and the finished body
      disagree on whether a statement resumes after a recursive call
    [Loopify]; [oa] folds over a [list b] calling [ob], inside [6 + ..], and
    over a [list a] calling itself.  With either fold gone the check accepts.
    The C++ is right without the check.
    Next to [loopify_function_constant_resume_plan] (fixed).
    Found by cranefuzz round 55 (FZ_ADT).
    Expected: extracts; [t = 11]. *)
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
