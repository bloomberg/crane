(** Crane bug: inside a functor (a C++ template struct), [fold_left] over a
    list of functions whose codomain is an alias hiding an arrow
    ([st A := nat -> A * nat]): the step's accumulator parameter is written
    at the flattened grouping, [List<crane::fn<std::pair<..>(uint64_t,
    uint64_t)>>], while the accumulator is the alias's curried
    [List<crane::fn<st<uint64_t>(uint64_t)>>]: "no matching member function
    for call to 'fold_left'" (under CRANE_CHECK_IR: typed fit, destination,
    convert, list <- list).  The same definition in a plain Module, or with
    the arrows written out instead of the alias, compiles.  The family of
    round 40's alias-hidden arrows (deque_alias_function_elements, fixed in
    ea10c1c65), missed inside a functor.  The functor's parameter is unused.
    Found by cranefuzz (round 45, default mode, seed 45001).
    Expected: compiles; [r = 7]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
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
End FunctorAliasArrowFoldAcc.

Crane Extraction "functor_alias_arrow_fold_acc" FunctorAliasArrowFoldAcc.
