(** Crane bug: compile error, "no matching function for call to 'iter0'".
    [iter] is the one of the ITree library's class of iterative categories, at
    [ktree ioE]:
      CategoryOps::iter0<crane::obj, Kleisli<crane::obj, ..>>(..)
    Under [CRANE_CHECK_IR=1] extraction stops in the check of a variable's
    representation instead.  [ITree.iter], which the instance is, is
    extracted.
    Found by cranefuzz round 59 (hand probe).
    Expected: compiles; [t] prints "aaa" and answers 4. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Basics.CategoryOps.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ItreeIterOfTheCategory.
Definition t : itree ioE nat :=
  iter (C := ktree ioE) (bif := sum)
    (fun n : nat => match n with
                    | O => Ret (inr 4)
                    | S k => print "a" ;; Ret (inl k)
                    end) 3.
End ItreeIterOfTheCategory.

Crane Extraction "itree_iter_of_the_category" ItreeIterOfTheCategory.
