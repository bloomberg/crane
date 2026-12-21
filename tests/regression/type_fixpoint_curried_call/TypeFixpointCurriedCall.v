(** Crane bug: a value whose type is a type-level fixpoint ([curried])
    is extracted as crane::obj and then called directly; the C++ fails
    with "type 'curried<R>' (aka 'crane::obj') does not provide a call
    operator". Expected: [use = 3]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Stdlib Require Import Lists.List. Import ListNotations.

Module TypeFixpointCurriedCall.
Fixpoint curried (ts : list bool) (R : Type) : Type :=
  match ts with [] => R | t :: ts' => (if t then nat else bool) -> curried ts' R end.
Fixpoint args (ts : list bool) : Type :=
  match ts with [] => unit | t :: ts' => (if t then nat else bool) * args ts' end.
Fixpoint uncurry (ts : list bool) (R : Type) : curried ts R -> args ts -> R :=
  match ts with
  | [] => fun r _ => r
  | t :: ts' => fun f vs => uncurry ts' R (f (fst vs)) (snd vs)
  end.
Definition use : nat := uncurry [true; true] nat (fun a b => a + b) (1, (2, tt)).
End TypeFixpointCurriedCall.

Crane Extraction "type_fixpoint_curried_call" TypeFixpointCurriedCall.
