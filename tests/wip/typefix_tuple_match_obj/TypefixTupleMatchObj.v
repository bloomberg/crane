(** Crane bug (found by qedb's verified SQL parser, Crane ab560bf92).
    A value whose type is a type-level fixpoint ([tuple n], computed by
    recursion on [n]) is a [crane::obj]. Matching on a component of it,
    here [fst vs : res nat], emits [_sv.v()] on the [crane::obj] without
    first any_cast-ing it to [Res<...>], so the C++ does not compile
    ("no member named 'v' in 'crane::obj'").
    Expected: extracts and compiles; [test] is 7.
    Actual: clang error, no member named 'v' in 'crane::obj'.
    In qedb the same pattern is Parser/Symbols.v's [uncurry_res], which
    matches on the [Res string (nt_value x)] head of a [symbols_semty ys]
    tuple; there the final [any_cast] is also to [Res<obj, obj>] where
    [Res<std::string, R>] is returned, and [option] values read out of
    the erased semantic values become [optional<obj>] where
    [optional<Expression>] is expected. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module TypefixTupleMatchObj.

Inductive res (A : Type) : Type := ROk (a : A) | RErr (m : nat).
Arguments ROk {A}. Arguments RErr {A}.

Fixpoint tuple (n : nat) : Type :=
  match n with O => unit | S k => (res nat * tuple k)%type end.

Fixpoint first_err (n : nat) : tuple n -> nat :=
  match n with
  | O => fun _ => 0
  | S k => fun vs => match fst vs with ROk _ => first_err k (snd vs) | RErr m => m end
  end.

Definition test : nat := first_err 2 (ROk 3, (RErr 7, tt)).

End TypefixTupleMatchObj.

Crane Extraction "typefix_tuple_match_obj" TypefixTupleMatchObj.
