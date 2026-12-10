(** Crane bug: a local fixpoint returning a function of functions,
    [(nat -> bool) -> (nat -> bool)], partially applied to its list and
    accumulator and handed to [twice] at [A := nat -> bool].  The fixpoint
    is eta-expanded to take the returned function's arguments flat, so the
    partial application is a two-argument closure
    [(crane::fn<bool(uint64_t)>, uint64_t) -> bool], where [twice] needs a
    callable from [A] to [A]: "no matching function for call to 'twice'"
    (under CRANE_CHECK_IR: typed fit, destination, regroup, a closure in a
    curried slot).  Of the family of round 43's
    [local_fix_curried_function_list] (fixed in 6def06a61 for an argument
    whose type differs from its parameter only in grouping), which this
    closure escapes.  The list's [string] literal matters only in that a
    literal [list nat] lets the call be specialised away.
    Found by cranefuzz (round 45, default mode, seed 45003).
    Expected: compiles; [t [1] = true], [t [] = false]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt Mapping.Std.
From Corelib Require Import PrimString.
From Stdlib Require Import List. Import ListNotations.

Module LocalFixPartialFlatClosure.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).

Definition t (l : list nat) : bool :=
  existsb (twice (let fix go (k : list string) (acc : (nat -> bool) -> (nat -> bool))
                      : (nat -> bool) -> (nat -> bool) :=
                    match k with [] => acc | _ :: r => go r acc end
                  in go [""%pstring] (fun _ _ => true))
                 (fun _ => true)) l.
End LocalFixPartialFlatClosure.

Crane Extraction "local_fix_partial_flat_closure" LocalFixPartialFlatClosure.
