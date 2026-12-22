(** Crane bug: compile error under -Werror, "self-comparison always evaluates to
    true".  A name bound to [Ret a] is replaced by [a], and the comparison of
    the two is written as it stands:
      if (a == a) { .. }
    In a pure function ([let b := a in if Nat.eqb a b ..]) it
    compiles.
    Found by cranefuzz round 57 (FZ_EFF).
    Expected: compiles; [t = 1]. *)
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
