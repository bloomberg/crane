(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A reified tree with a bind, written in a definition that answers a
    number: the bind builds the tree there as it does in [p1], a definition
    answering a tree.  It was written as statements, for the definition is no
    tree's: where the bound value was read the C++ did not compile, and
    where it was not the event was lost, silently ([b] was 0).  [a = 2], [b = 2], [c = 1], [d = 1], [e = 5], [g = 2], [h = 5]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
From Crane Require Import Monad.ITreeReified.
From ITree Require Import ITree.
Import ITreeNotations.
Local Open Scope itree_scope.
Module ItreeReifiedBindInPureFunction.
  Variant logE : Type -> Type := Log : nat -> logE unit | Rd : logE nat.
  Fixpoint cnt {R : Type} (fuel : nat) (t : itree logE R) : nat :=
    match fuel with
    | O => 0
    | S f => match observe t with RetF r => 0 | TauF t' => cnt f t'
      | VisF e k => match e in logE X return (X -> itree logE R) -> nat with Log n => fun k => 1 + n + cnt f (k tt) | Rd => fun k => 1 + cnt f (k 3) end k end
    end.
  Definition p1 : itree logE nat := trigger (Log 1) ;; Ret 7.
  Definition a : nat := cnt 50 p1.
  Definition b : nat := cnt 50 (trigger (Log 1) ;; Ret 7).
  Definition c : nat := cnt 50 (x <- trigger Rd ;; Ret (x + 1)).
  Definition d : nat := cnt 50 (trigger Rd ;; Ret 7).
  Definition e : nat := cnt 50 (trigger (Log 1) ;; trigger (Log 2) ;; Ret 7).
  Definition g : nat := cnt 50 (ITree.bind (trigger (Log 1)) (fun _ => Ret 7)).
  Definition h : nat := cnt 50 (x <- trigger Rd ;; trigger (Log x) ;; Ret 7).
End ItreeReifiedBindInPureFunction.
Crane Extraction "itree_reified_bind_in_pure_function" ItreeReifiedBindInPureFunction.
