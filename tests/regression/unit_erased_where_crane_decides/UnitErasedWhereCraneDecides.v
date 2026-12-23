(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Where [unit] is erased and where it is [std::monostate]
    (docs/Design-Principles.md, principle 7).  [say] answers [void] and [mk]
    takes no parameter; [ev]'s field declared [unit] is not stored, and [sig],
    with no other field, is an enum; [act], a local action whose answer nothing
    reads, answers [void].  The field of [box] is declared [A], and at
    [A := unit] it is a [std::monostate], as is the element of a list.
    Expected: [t] prints "aabx" and answers 12. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Basics.CategoryOps.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module UnitErasedWhereCraneDecides.

Inductive ev : Type := Tick : unit -> nat -> ev | Tock : nat -> unit -> ev.
Inductive sig : Type := Stop : unit -> sig | Go : unit -> sig.
Inductive box (A : Type) : Type := Box : A -> nat -> box A.
Arguments Box {A} _ _.

Definition say (s : string) : itree ioE unit := print s.
Definition mk (u : unit) : ev := Tock 3 u.

Definition weigh (e : ev) : nat := match e with Tick _ n => n | Tock n _ => S n end.
Definition go (s : sig) : nat := match s with Stop _ => 0 | Go _ => 1 end.
Definition held {A : Type} (b : box A) : nat := match b with Box _ n => n end.

Definition t : itree ioE nat :=
  let act := say "a" in
  act ;; act ;;
  say "b" ;;
  u <- say "x" ;;
  Ret (weigh (mk u) + weigh (Tick u 2) + go (Go tt) + held (Box u 3) + length [u; tt]).

End UnitErasedWhereCraneDecides.

Crane Extraction "unit_erased_where_crane_decides" UnitErasedWhereCraneDecides.
