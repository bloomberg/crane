(** Crane bug (from qedb, Parser/Symbols.v [sem_res]; installed Crane
    8a3ec78dd): Expected: extracts, compiles, [result] is true.
    Actual: the generated C++ does not compile. The family of the
    [existT] is a type-level function of the key ([entry_semty k], a
    predicate and an action as ParseALot's [production_semty]) whose
    action returns [Res nat (value k)]: the action in [e1] is built as
    [Res<crane::obj, crane::obj>] where the pair's type says
    [Res<Nat, crane::obj>], and [run] matches its result as
    [Res<Nat, Nat>] (std::variant "type not found in type list"). In
    qedb (grammar entries, [nt_semty x := Res string (nt_value x)]) the
    same mismatch compiled and threw std::bad_any_cast on every
    statement; qedb uses an inductive indexed by the key ([sem_res])
    instead of [Res E (f k)]. *)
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
