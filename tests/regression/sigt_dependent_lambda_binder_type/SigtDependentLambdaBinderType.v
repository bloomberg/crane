(** An [existT] whose family is a type-level function of the key
    ([entry_semty k]: a predicate and an action over [args k], as
    ParseALot's [production_semty]), the action returning
    [Res nat (value k)] (from qedb, Parser/Symbols.v [sem_res]).  The
    closed [nat] stays concrete and only the key-dependent [value k] is
    boxed: the action in [e1] is built at [Res<Nat, crane::obj>], the type
    the pair stores it at, and [run] matches its result at the type the
    stored callable returns, opening [v] at [nat].  The argument [(2, 3)]
    goes into the box at the erased shape [Prod<crane::obj, crane::obj>]
    and the action reads it back at [Prod<Nat, Nat>]. *)
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module SigtDependentLambdaBinderType.

Inductive Res (E A : Type) : Type :=
| ROk : A -> Res E A
| RErr : E -> Res E A.
Arguments ROk {E A} _.
Arguments RErr {E A} _.

Inductive key : Type := KA | KB.

Definition value (k : key) : Type := match k with KA => nat | KB => bool end.
Definition args (k : key) : Type := match k with KA => nat * nat | KB => nat end.

(** A predicate and an action over the key's arguments, as ParseALot's
    [production_semty]. *)
Definition entry_semty (k : key) : Type := ((args k -> bool) * (args k -> Res nat (value k)))%type.
Definition entry : Type := {k : key & entry_semty k}.

Definition e1 : entry :=
  @existT _ entry_semty KA (fun _ => true, fun p => ROk (fst p + snd p)).

Definition run (e : entry) : nat :=
  match e with
  | @existT _ _ KA (p, f) =>
      if p (2, 3) then match f (2, 3) with ROk v => v | RErr m => m end else 0
  | @existT _ _ KB _ => 0
  end.

Definition result : bool := Nat.eqb (run e1) 5.

End SigtDependentLambdaBinderType.

Crane Extraction "sigt_dependent_lambda_binder_type" SigtDependentLambdaBinderType.
