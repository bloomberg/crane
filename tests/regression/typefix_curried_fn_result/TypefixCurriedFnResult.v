(** From qedb's verified SQL parser: a lambda whose type is a type-level
    fixpoint ([curried ys R]) with a function result [R = nat -> nat], here
    a partial application [fun _ => g None].  [crane_erase_fn] boxes the
    inner C++ lambda its adapter returns, and [apply1] reads the result back
    at [crane::fn<uint64_t(uint64_t)>]: a closure is boxed erased
    ([crane_convert] into [crane::obj]), as a curried
    [crane::fn<crane::obj(crane::obj)>] that [crane_any_cast] recovers at the
    concrete signature, not as its unnameable lambda type.  [test] is 15. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module TypefixCurriedFnResult.

Inductive sym : Type := A | B.
Definition semty (s : sym) : Type := match s with A => nat | B => bool end.

Fixpoint curried (ys : list sym) (R : Type) : Type :=
  match ys with
  | [] => R
  | y :: ys' => semty y -> curried ys' R
  end.

Fixpoint apply1 (ys : list sym) (R : Type) : curried ys R -> R :=
  match ys with
  | [] => fun r => r
  | A :: ys' => fun f => apply1 ys' R (f 1)
  | B :: ys' => fun f => apply1 ys' R (f true)
  end.

Definition g (c : option nat) (n : nat) : nat :=
  match c with None => n + 10 | Some k => n + k end.

Definition act : curried [B] (nat -> nat) := fun _ => g None.

Definition test : nat := apply1 [B] (nat -> nat) act 5.

End TypefixCurriedFnResult.

Crane Extraction "typefix_curried_fn_result" TypefixCurriedFnResult.
