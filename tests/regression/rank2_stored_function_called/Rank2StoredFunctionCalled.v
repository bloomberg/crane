(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Polymorphic functions stored in a list or a record's field, where they
    are at the box, and called at a type: the arguments are converted as they
    enter the box ([std::optional<crane::obj>] built from an
    [std::optional<X>] holds the whole optional in its box), and the results
    as they leave it.
    Expected: compiles; [t1 .. t8 = 24, 24, 42, 24, 12, 24, 4, 4]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module Rank2StoredFunctionCalled.

Definition f_option : forall X, option X -> option X := fun X a => a.
Definition u_option (h : forall X, option X -> option X) : nat := match h nat (Some 4) with Some n => n | None => 0 end.
Definition t1 : nat :=
  fold_left (fun acc (h : forall X, option X -> option X) => acc * 5 + u_option h)
    (@cons (forall X, option X -> option X) (fun X x => f_option X x) (@cons (forall X, option X -> option X) (fun X x => f_option X x) nil)) 0.

Definition f_option_list : forall X, option X -> option X := fun X a => a.
Definition u_option_list (h : forall X, option X -> option X) : nat := match h (list nat) (Some [4]) with Some l => hd 0 l | None => 0 end.
Definition t2 : nat :=
  fold_left (fun acc (h : forall X, option X -> option X) => acc * 5 + u_option_list h)
    (@cons (forall X, option X -> option X) (fun X x => f_option_list X x) (@cons (forall X, option X -> option X) (fun X x => f_option_list X x) nil)) 0.

Definition f_pair : forall X, X * nat -> X * nat := fun X a => a.
Definition u_pair (h : forall X, X * nat -> X * nat) : nat := let p := h nat (3, 4) in fst p + snd p.
Definition t3 : nat :=
  fold_left (fun acc (h : forall X, X * nat -> X * nat) => acc * 5 + u_pair h)
    (@cons (forall X, X * nat -> X * nat) (fun X x => f_pair X x) (@cons (forall X, X * nat -> X * nat) (fun X x => f_pair X x) nil)) 0.

Definition f_thunk : forall X, (nat -> X) -> X := fun X a => a 1.
Definition u_thunk (h : forall X, (nat -> X) -> X) : nat := h nat (fun n => n + 3).
Definition t4 : nat :=
  fold_left (fun acc (h : forall X, (nat -> X) -> X) => acc * 5 + u_thunk h)
    (@cons (forall X, (nat -> X) -> X) (fun X x => f_thunk X x) (@cons (forall X, (nat -> X) -> X) (fun X x => f_thunk X x) nil)) 0.

Definition f_church : forall X, (X -> X) -> X -> X := fun X g x => g (g x).
Definition u_church (h : forall X, (X -> X) -> X -> X) : nat := h nat S 0.
Definition t5 : nat :=
  fold_left (fun acc (h : forall X, (X -> X) -> X -> X) => acc * 5 + u_church h)
    (@cons (forall X, (X -> X) -> X -> X) (fun X g x => f_church X g x) (@cons (forall X, (X -> X) -> X -> X) (fun X g x => f_church X g x) nil)) 0.

Definition f_bare : forall X, X -> X := fun X x => x.
Definition u_bare (h : forall X, X -> X) : nat := h nat 4.
Definition t6 : nat :=
  fold_left (fun acc (h : forall X, X -> X) => acc * 5 + u_bare h)
    (@cons (forall X, X -> X) (fun X x => f_bare X x) (@cons (forall X, X -> X) (fun X x => f_bare X x) nil)) 0.

(** Stored in a record's field, called through its projection and out of a
    match. *)
Record r : Type := R { run : forall X, option X -> option X }.
Definition t7 : nat := (fun b : r => u_option (fun X x => run b X x)) (R (fun X x => f_option X x)).
Definition through_match (b : r) : nat := match b with R h => u_option h end.
Definition t8 : nat := through_match (R (fun X x => f_option X x)).

End Rank2StoredFunctionCalled.

Crane Extraction "rank2_stored_function_called" Rank2StoredFunctionCalled.
