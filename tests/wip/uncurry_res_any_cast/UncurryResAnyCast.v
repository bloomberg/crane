(** Crane bug (found by qedb's verified SQL parser, Parser/Symbols.v's
    [uncurry_res]). [curried n R] is a type-level fixpoint, so it is a
    [crane::obj]. At [n = 0] [uncurry_res] returns its [curried 0 (res
    nat R)] argument as a [res nat R]; the [crane::obj] is any_cast to
    [res<crane::obj, crane::obj>], every type argument erased, although
    the value was stored by [curried_map]'s [ROk] at [res<uint64_t,
    uint64_t>]. The two representations disagree, so the cast throws.
    Expected: [test] is 9.
    Actual: std::bad_any_cast at run time. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module UncurryResAnyCast.

Inductive res (E A : Type) : Type := ROk (a : A) | RErr (m : E).
Arguments ROk {E A}. Arguments RErr {E A}.

Fixpoint curried (n : nat) (R : Type) : Type :=
  match n with O => R | S k => nat -> curried k R end.

Fixpoint uncurry_res (n : nat) (R : Type) : curried n (res nat R) -> res nat R :=
  match n with
  | O => fun r => r
  | S k => fun f => uncurry_res k R (f 1)
  end.

Fixpoint curried_map (n : nat) {A B : Type} (g : A -> B) : curried n A -> curried n B :=
  match n with
  | O => fun a => g a
  | S k => fun f v => curried_map k g (f v)
  end.

Definition test : nat :=
  match uncurry_res 2 nat (curried_map 2 (@ROk nat nat) (fun a b => a + b + 7)) with
  | ROk v => v
  | RErr m => m
  end.

End UncurryResAnyCast.

Crane Extraction "uncurry_res_any_cast" UncurryResAnyCast.
