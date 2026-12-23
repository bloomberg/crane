(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Actions answering actions answering actions: each is a function of
    nothing, [crane::fn<crane::fn<crane::fn<uint64_t()>()>()>], and none is
    merged with the next.  In [t_choice] the two branches of a conditional
    are such actions, two closures of no common type.
    Found by cranefuzz (FZ_EFFX).
    Expected: [t] prints nothing and answers 2, [t_choice] prints nothing and
    answers 5 at [true] and 6 at [false]. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ActionsNestedThreeDeep.

Notation I := (itree ioE).

Definition pick {A : Type} (c : bool) (x y : A) : A := if c then x else y.

Definition t : I nat :=
  a <- (b <- pick false
               (match Some (Ret (Ret (Ret 5 : I nat) : I (I nat)) : I (I (I nat))) with
                | Some a => a
                | None => Ret (Ret (Ret 1 : I nat) : I (I nat))
                end)
               (Ret (Ret (Ret 2 : I nat) : I (I nat))) ;; b) ;;
  a.

Definition t_choice (c : bool) : I nat :=
  a <- (b <- (if c then (Ret (Ret (Ret 5 : I nat) : I (I nat)) : I (I (I nat)))
              else Ret (Ret (Ret 6 : I nat) : I (I nat))) ;; b) ;;
  a.

End ActionsNestedThreeDeep.

Crane Extraction "actions_nested_three_deep" ActionsNestedThreeDeep.
