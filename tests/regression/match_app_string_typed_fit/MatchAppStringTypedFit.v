(** Regression: matching on [nil ++ go [] [""]], where [go] is a local
    fixpoint over a [list string] accumulator, with branches returning a
    [list nat].  The scrutinee was lowered under the enclosing return type,
    so [app], whose arguments state no type Crane reads, was instantiated
    at [list nat] and the fix's [list string] put in a [list nat] slot,
    failing the IR check (typed fit, destination, unrelated).  A scrutinee
    is now lowered under the type matched, and [t = [8]].
    Found by cranefuzz (round 44, default mode, seed 44001). *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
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
