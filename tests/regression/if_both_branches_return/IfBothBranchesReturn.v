(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A [void] function whose body ends with a conditional both branches of
    which only return.  Dropping the trailing [return;] of each branch left
    [if (b) {}]; the conditional is its condition, evaluated only where it
    may have an effect, and a branch left empty inside another is an early
    exit. *)

From Corelib Require Import PrimInt63.
From Corelib Require PrimString.
From Crane Require Extraction.
From Crane Require Import Mapping.Std.
From Crane Require Import Monad.ITree Mapping.Std.IO.
Import PrimString.PStringNotations.
Open Scope pstring_scope.

Module IfBothBranchesReturn.

Definition both_nothing (b : bool) : itree ioE unit := if b then Ret tt else Ret tt.

Definition then_nothing (b : bool) : itree ioE unit := if b then Ret tt else print_endline "no".

Definition nested (b c : bool) : itree ioE unit :=
  if b then (if c then Ret tt else Ret tt) else print_endline "no".

Definition flip (b : bool) : bool := match b with true => false | false => true end.

Definition on_call (b : bool) : itree ioE unit := if flip b then Ret tt else Ret tt.

End IfBothBranchesReturn.

Crane Extraction "if_both_branches_return" IfBothBranchesReturn.
