(** A match on an option, in an argument position, whose branches are
    lists of functions returning an alias that hides an arrow
    ([st A := nat -> A * nat]): the lambda computing it was declared at the
    flattened element type, [List<fn<pair(fn<...>, nat)>>], while the
    branches and [nth_or] use the curried one, [List<fn<st<bool>(st<nat>)>>]
    (typed-fit check; no viable conversion without it).  Ephyra round 42.

    Fixed: a lambda computing a value of a type holding functions is
    declared at its slot's type where that groups the functions' arrows
    otherwise ([Match_types.declared_at]).  Expected: [t] is 1. *)

From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module OptionMatchAliasFunctionList.

Definition st (A : Type) : Type := nat -> A * nat.
Definition sret {A : Type} (a : A) : st A := fun s => (a, s).
Definition nth_or {A : Type} (l : list A) (n : nat) (d : A) : A := nth n l d.

Definition h (a : option nat) : st nat -> st bool :=
  nth_or (match a with
          | Some _ => [fun _ : st nat => sret false]
          | None => @nil (st nat -> st bool)
          end) 0 (fun _ : st nat => sret true).

Definition t : nat := if fst (h None (sret 3) 0) then 1 else 2.

End OptionMatchAliasFunctionList.

Crane Extraction "option_match_alias_function_list" OptionMatchAliasFunctionList.
