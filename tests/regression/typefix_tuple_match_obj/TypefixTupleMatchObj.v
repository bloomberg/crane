(** Regression (from qedb's verified SQL parser): a value whose type is a
    type-level fixpoint ([tuple n], computed by recursion on [n]) is a
    [crane::obj], and its components are boxes stored at the canonical
    erased shape.  Matching on one, here [fst vs : res nat], opens the
    component at that shape ([res<crane::obj>]) and matches there, so the
    C++ compiles and [test] is 7. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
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
