From Crane Require Import Monads.ITree.

From ITree Require Import Basics.Basics Basics.CategoryOps.

#[local] Open Scope itree_scope.

(** A computation in [E] to run as one step, with no other thread
    interleaved. *)
Variant atomicE E : Type -> Type :=
| Atomic : forall {A} (t : itree E A), atomicE E A.

Arguments Atomic {E} {A} (_).

(** Handle [Atomic t] by running [t] in place. *)
Definition handle_atomic {E F} `{E -< F} : atomicE E ~> itree F :=
  fun _ e =>
    match e with
    | Atomic t => translate subevent t
    end.

(** Run every [Atomic] block of a computation in place. *)
Definition run_atomic {E F} `{E -< F} : itree (atomicE E +' F) ~> itree F :=
  interp (case_ handle_atomic (id_ _)).

Arguments run_atomic {E F H T} (t).
