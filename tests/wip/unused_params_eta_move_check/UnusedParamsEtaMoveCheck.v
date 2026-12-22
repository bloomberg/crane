(** Crane bug, under [CRANE_CHECK_IR] only: extraction of [h] fails with
      Crane IR check (callable convention): in h, the body moves out of
      _x0, which the plan lends it
    [h]'s two unused parameters are [_x] and [_x0].  The partial application
    [nth_or [] 0] is a closure whose own parameter is called [_x0] too, and
    is moved, rightly, into the call it completes: the check takes that move
    for one of [h]'s parameter.  With one unused parameter it passes, as it
    does returning [nat]; without the check the C++ is right.
    Found by cranefuzz (round 50, seeds 50004, 50007 and 50013).
    Expected: extracts; [t = 0]. *)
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
