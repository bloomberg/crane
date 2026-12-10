(** Crane bug: matching on [nil ++ go [] [""]], where [go] is a local
    fixpoint over a [list string] accumulator, and returning a [list nat]
    from the branches fails the IR check: "a value of type list string put
    in a slot of type list N/nat (destination, unrelated)".  The C++ Crane
    prints without the check is right ([t = [8]]); some node of the IR
    carries the scrutinee's type where the branch's belongs.  Needs the
    string literal: with [bool] elements or an empty accumulator it passes.
    Found by cranefuzz (round 44, default mode, seed 44001).
    Expected: extraction passes [CRANE_CHECK_IR] and [t = [8]]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.NatInt.
From Corelib Require Import PrimString.
From Stdlib Require Import List. Import ListNotations.

Module MatchAppStringTypedFit.
Definition t : list nat :=
  match (@nil string ++ (let fix go (l : list nat) (acc : list string) : list string :=
                            match l with [] => acc | _ :: r => go r acc end
                          in go [] [""%pstring])) with
  | [] => []
  | _ :: _ => [8]
  end.
End MatchAppStringTypedFit.

Crane Extraction "match_app_string_typed_fit" MatchAppStringTypedFit.
