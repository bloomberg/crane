(** Regression: [fold_left] over a list of functions whose codomain is an
    alias hiding an arrow ([st A := nat -> A * nat]): the step's
    accumulator parameter was written at the flattened grouping,
    [List<crane::fn<std::pair<..>(uint64_t, uint64_t)>>], while the
    accumulator is the alias's curried [List<crane::fn<st<uint64_t>(uint64_t)>>]:
    "no matching member function for call to 'fold_left'".  A lambda took
    its slot's grouping only for a parameter that is itself a function; one
    whose type holds functions (a list of them) the slot groups otherwise
    through an alias is now regrouped as the slot groups it.  First seen
    inside a functor; a plain Module only seemed to compile because the
    fold over [[]] was evaluated away ([h2] folds over a parameter).
    Found by cranefuzz (round 45, default mode, seed 45001).
    Expected: compiles; [r = 7], [r2 = 7]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List. Import ListNotations.

Module FunctorAliasArrowFoldAcc.
Definition st (A : Type) : Type := nat -> A * nat.

Module Type SIG. Parameter t : Type. End SIG.

Module F (E : SIG).
Definition h : list (nat -> st nat) :=
  fold_left (fun (acc : list (nat -> st nat)) (_ : bool) => acc) [] [fun _ s => (0, s)].
End F.

Module E1 <: SIG. Definition t := nat. End E1.
Module A := F E1.

Definition r : nat := match A.h with f :: _ => fst (f 1 7) + snd (f 1 7) | [] => 100 end.

Definition h2 (l : list bool) : list (nat -> st nat) :=
  fold_left (fun (acc : list (nat -> st nat)) (_ : bool) => acc) l [fun _ s => (0, s)].

Definition r2 : nat := match h2 [true; false] with f :: _ => fst (f 1 7) + snd (f 1 7) | [] => 100 end.
End FunctorAliasArrowFoldAcc.

Crane Extraction "functor_alias_arrow_fold_acc" FunctorAliasArrowFoldAcc.
