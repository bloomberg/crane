(** A local fixpoint returning a list of functions of a function type,
    [list ((nat -> bool) -> (nat -> bool))], called where [hd_or] takes the
    list: the fixpoint's lambda is declared at the type with the elements'
    arrows flattened, [List<fn<bool(fn<bool(nat)>, nat)>>], while [hd_or]
    is instantiated at the curried element type its type argument writes,
    [fn<fn<bool(nat)>(fn<bool(nat)>)>] (typed fit, argument convert; no
    matching function for call to 'hd_or' without the check).
    Pre-existing on main.  Ephyra round 43.

    Blocker: no conversion regroups the elements of a list, and the
    fixpoint's declared type is read off its Core type alone; its result
    would have to be declared at the grouping of the slot its one call
    fills, which the lowering of the [let] binding it does not know.
    Expected: [t] is 1. *)

From Crane Require Import Mapping.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module LocalFixCurriedFunctionList.

Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).
Definition hd_or {A : Type} (d : A) (l : list A) : A := match l with [] => d | x :: _ => x end.

Definition t : nat :=
  if twice (hd_or (fun y : nat -> bool => y)
                  (let fix go (l : list nat) (acc : list ((nat -> bool) -> (nat -> bool))) {struct l} :=
                     match l with [] => acc | _ :: r => go r acc end in
                   go [] []))
           (fun _ : nat => true) 3
  then 1 else 2.

End LocalFixCurriedFunctionList.

Crane Extraction "local_fix_curried_function_list" LocalFixCurriedFunctionList.
