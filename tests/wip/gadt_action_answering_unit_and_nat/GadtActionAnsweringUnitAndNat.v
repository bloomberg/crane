(** Crane bug: compile error, "no viable conversion from returned value of type
    'uint64_t' to function return type 'std::monostate'".  An operation [op A] is
    interpreted by an action answering [A], where one constructor has
    [A := unit] and another [A := nat].  The interpreter is a template, and at
    [std::monostate] the [nat] branch returns a number.
    With [bool] in place of [unit], or a pure interpreter, it compiles.
    Found by cranefuzz round 59 (hand probe).
    Expected: compiles; [t] prints "a" and answers 4. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module GadtActionAnsweringUnitAndNat.
Inductive op : Type -> Type :=
| Say (s : string) : op unit
| Next (n : nat) : op nat.

Definition run {A : Type} (o : op A) : itree ioE A :=
  match o in op A return itree ioE A with
  | Say s => print s
  | Next n => Ret (n + 1)
  end.

Definition t : itree ioE nat := run (Say "a") ;; run (Next 3).
End GadtActionAnsweringUnitAndNat.

Crane Extraction "gadt_action_answering_unit_and_nat" GadtActionAnsweringUnitAndNat.
