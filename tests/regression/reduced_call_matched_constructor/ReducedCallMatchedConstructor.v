(** A call of a fixpoint on a constructor in the parameter it matches,
    [String.get 0 ""], is reduced to the constructor it returns, [None];
    the match around it was left on that constructor, a temporary
    [std::optional<Ascii>()] the [Some] branch bound by reference
    ([-Wdangling-gsl]) and evaluated twice.  A match on a constructor a
    reduction leaves is now reduced where its branch binds nothing, and a
    constructor is no longer taken for a scrutinee a match may mention
    more than once.  Ephyra round 42.
    Expected: [t] is 110. *)

From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import Ascii Strings.String.

Module ReducedCallMatchedConstructor.

Definition score (s : string) : nat :=
  String.length s * 13 + (match String.get 0 s with Some c => Ascii.nat_of_ascii c | None => 0 end).

Definition t : nat :=
  score (String (match String.get 0 ""%string with Some c => c | None => "a"%char end) ""%string).

End ReducedCallMatchedConstructor.

Crane Extraction "reduced_call_matched_constructor" ReducedCallMatchedConstructor.
