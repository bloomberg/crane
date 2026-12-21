(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A value held at the box -- a Church numeral bound by a lambda that a
    rank-3 parameter erases ([k : church -> nat]), a transformation passed
    to one ([k : (forall X, ...) -> nat]) -- passed where its quantifier is
    expected: eta-expanded into a generic lambda over [X] whose body applies
    the box.  Fixed: the coercion from the box's arrows to the quantifier's
    body was dropped when the application was made canonical, so the box
    was called with [crane::fn<X(X)>] and [X] arguments it does not take,
    and returned a [crane::obj] where [X] is wanted.  Now each argument
    enters the box ([crane_erase_fn]) and the result leaves it
    ([crane_any_cast<X>], [crane_convert<std::optional<X>>]). *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module Rank2BoxOpenedAtQuantifier.
  Definition church : Type := forall X, (X -> X) -> X -> X.
  Definition c_zero : church := fun X f x => x.
  Definition c_two : church := fun X f x => f (f x).
  Definition c_succ (c : church) : church := fun X f x => f (c X f x).
  Definition c_nat (c : church) : nat := c nat S 0.
  Definition app (k : church -> nat) : nat := k c_two.
  Definition t_1 : nat := app (fun c => c_nat c).
  Definition t_2 : nat := app (fun c => c_nat (c_succ c) * 10 + c_nat c).
  Definition nt3 : forall X, list X -> option X := fun _ a => match rev a with x :: _ => Some x | [] => None end.
  Definition use (h : forall X, list X -> option X) : nat :=
    match h nat [2; 3; 4] with Some n => n | None => 0 end + match h bool [true] with Some true => 10 | _ => 0 end.
  Definition rank3 (k : (forall X, list X -> option X) -> nat) : nat := k nt3 * 7 + k (fun X l => hd_error l).
  Definition t_3 : nat := rank3 (fun h => use h + 1).
End Rank2BoxOpenedAtQuantifier.

Crane Extraction "rank2_box_opened_at_quantifier" Rank2BoxOpenedAtQuantifier.
