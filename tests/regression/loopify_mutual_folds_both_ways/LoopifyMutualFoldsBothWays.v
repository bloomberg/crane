(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Under [Loopify], two mutual functions each folding over lists of both
    types, as definitions ([oa]) and as a local fixpoint ([h]): the machine
    of each takes in a fold that calls it, never one that only calls the
    other.
    Next to [loopify_mutual_fold_resume_plan].
    Expected: [t1] and [t2] are 151. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Set Crane Loopify.
Module LoopifyMutualFoldsBothWays.
Inductive a : Type := A0 : list b -> a | A1 : list a -> a | A2 : option b -> a
with b : Type := B1 : a -> b | B2 : b -> list a -> list b -> b.
Definition h (k : nat) (t0 : a) : nat :=
  (fix oa (t : a) : nat :=
  match t with
  | A0 l => k + fold_left (fun (s : nat) (y : b) => s * 3 + ob y) l 1
  | A1 l => fold_left (fun (s : nat) (x : a) => s * 3 + oa x) l 1
  | A2 o => match o with Some y => S (ob y) | None => k end
  end
with ob (t : b) : nat := match t with B1 l => S (oa l) | B2 y l m => ob y + fold_left (fun (s : nat) (x : a) => s * 3 + oa x) l 1 + fold_left (fun (s : nat) (y : b) => s * 2 + ob y) m 1 end for oa) t0.
Fixpoint oa (t : a) : nat :=
  match t with
  | A0 l => 6 + fold_left (fun (s : nat) (y : b) => s * 3 + ob y) l 1
  | A1 l => fold_left (fun (s : nat) (x : a) => s * 3 + oa x) l 1
  | A2 o => match o with Some y => S (ob y) | None => 6 end
  end
with ob (t : b) : nat := match t with B1 l => S (oa l) | B2 y l m => ob y + fold_left (fun (s : nat) (x : a) => s * 3 + oa x) l 1 + fold_left (fun (s : nat) (y : b) => s * 2 + ob y) m 1 end.
Definition v : a := A0 [B1 (A1 [A2 None; A0 []]); B2 (B1 (A2 None)) [A1 []; A2 None] [B1 (A2 (Some (B1 (A1 []))))]].
Definition t1 : nat := h 6 v.
Definition t2 : nat := oa v.
End LoopifyMutualFoldsBothWays.

Crane Extraction "loopify_mutual_folds_both_ways" LoopifyMutualFoldsBothWays.
