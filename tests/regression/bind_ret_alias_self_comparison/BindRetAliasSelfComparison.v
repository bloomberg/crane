(** A name bound to [Ret a] in an erased [itree] is another name for [a],
    as one bound by [let b := a] is, so a comparison of the two is decided
    rather than written [a == a], which [-Werror] refuses.
    Expected: [t = 1]. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module BindRetAliasSelfComparison.
Definition f (a : nat) : itree ioE nat :=
  b <- Ret a ;; if Nat.eqb a b then Ret 1 else Ret 2.

Definition t : itree ioE nat := f 3.
End BindRetAliasSelfComparison.

Crane Extraction "bind_ret_alias_self_comparison" BindRetAliasSelfComparison.
