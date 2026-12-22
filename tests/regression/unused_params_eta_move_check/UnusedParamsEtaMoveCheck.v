(** A closure whose own parameter shares a name with a parameter of the
    function it is written in.  [h]'s two unused parameters print as [_x]
    and [_x0]; the partial application [nth_or [] 0] is a closure whose
    parameter is [_x0] too, moved into the call it completes.  The
    callable-convention check under [CRANE_CHECK_IR] must not take that move
    for one of [h]'s lent parameter [_x0].  Found by cranefuzz (round 50,
    seeds 50004, 50007 and 50013).  Expected: [t = 0]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.


Module UnusedParamsEtaMoveCheck.
Definition pick {A : Type} (b : bool) (x y : A) : A := if b then x else y.
Definition nth_or {A : Type} (l : list A) (n : nat) (d : A) : A := nth n l d.
Definition h (y : nat) (x : list nat) : list nat := (pick true (nth_or [] 0) (fun l => l)) [].

Definition t : nat := length (h 1 [2]).
End UnusedParamsEtaMoveCheck.

Crane Extraction "unused_params_eta_move_check" UnusedParamsEtaMoveCheck.
