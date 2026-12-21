(** Regression (found by qedb's verified SQL parser, Parser/Symbols.v's
    [uncurry_res]). [curried n R] is a type-level fixpoint, so it is a
    [crane::obj]. At [n = 0] [uncurry_res] returns its [curried 0 (res
    nat R)] argument as a [res nat R]. The box may hold the value at its
    own instantiation ([curried_map]'s [ROk] at [res<uint64_t,
    uint64_t>]) or at the erased one (an action's [ROk] built under
    [curried]'s type, [res<crane::obj, crane::obj>]); it used to be
    any_cast to [res<crane::obj, crane::obj>] only, which threw
    std::bad_any_cast on the first. It is now read with
    [crane_any_cast<res<uint64_t, R>>], which accepts either.
    Expected: [test] is 9, [test_erased] is 10. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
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

(** The action's [ROk] built under [curried]'s type, at the erased instantiation. *)
Definition test_erased : nat :=
  match uncurry_res 2 nat (fun a b => ROk (a + b + 8)) with
  | ROk v => v
  | RErr m => m
  end.

End UncurryResAnyCast.

Crane Extraction "uncurry_res_any_cast" UncurryResAnyCast.
