(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The combinators of the ITree library's categories at [ktree ioE] and at
    [Fun]: [cat], [case_], [id_] and [loop].
    Expected: [t_cat] prints "fg" and answers 8, [t_case] prints "g" and
    answers 1, [t_id] prints nothing and answers 5, [t_loop] prints "lll" and
    answers 7, [t_fun] is 8. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Basics.CategoryOps.
Import ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ItreeCategoryCombinators.

Definition f (n : nat) : itree ioE nat := print "f" ;; Ret (S n).
Definition g (n : nat) : itree ioE nat := print "g" ;; Ret (n * 2).
Definition h (b : bool) : itree ioE nat := print "g" ;; Ret (if b then 1 else 2).

Definition step (p : nat + nat) : itree ioE (nat + nat) :=
  match p with
  | inl O => Ret (inr 7)
  | inl (S k) => print "l" ;; Ret (inl k)
  | inr n => Ret (inl n)
  end.

Definition t_cat : itree ioE nat := (cat (C := ktree ioE) f g) 3.
Definition t_case : itree ioE nat := (case_ (C := ktree ioE) (bif := sum) f h) (inr true).
Definition t_id : itree ioE nat := (id_ (C := ktree ioE) nat) 5.
Definition t_loop : itree ioE nat := (loop (C := ktree ioE) (bif := sum) step) 3.
Definition t_fun : nat := (cat (C := Fun) (fun x : nat => S x) (fun x => x * 2)) 3.

End ItreeCategoryCombinators.

Crane Extraction "itree_category_combinators" ItreeCategoryCombinators.
