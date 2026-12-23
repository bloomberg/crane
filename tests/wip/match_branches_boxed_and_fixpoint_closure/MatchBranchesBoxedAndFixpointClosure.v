(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A match given as an argument whose branches answer functions of two C++
    types: one a call answering a [crane::fn] ([vhd] at a function type), the
    other the closure over the last argument of a local fixpoint.  The
    immediately invoked lambda the match becomes states no return type.
    Expected: compiles; [t1 = 3], [t2 = 4].  Actual: "return type '(lambda)'
    must match previous return type 'crane::fn<nat(nat)>' when lambda
    expression has unspecified explicit return type".
    Found by cranefuzz (FZ_ADT, FZ_MORE). *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module MatchBranchesBoxedAndFixpointClosure.

Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).
Arguments vnil {A}.
Arguments vcons {A n}.

Fixpoint vof {A : Type} (l : list A) : vec A (length l) :=
  match l with [] => vnil | x :: r => vcons x (vof r) end.

Definition vhd {A : Type} {n : nat} (v : vec A (S n)) : A :=
  match v with vcons x _ => x end.

Definition f (q : list nat) : nat -> nat :=
  vhd (vcons
    (match q with
     | [] => vhd (vcons (fun y => y) (vof []))
     | _ :: _ =>
       (fix go (l : list nat) (a : nat -> nat) {struct l} : nat -> nat :=
          match l with
          | [] => a
          | x :: r => go r (go r a)
          end) q (fun y => S y)
     end) (vof [])).

Definition t1 : nat := f [] 3.
Definition t2 : nat := f [1] 3.

End MatchBranchesBoxedAndFixpointClosure.

Crane Extraction "match_branches_boxed_and_fixpoint_closure" MatchBranchesBoxedAndFixpointClosure.
