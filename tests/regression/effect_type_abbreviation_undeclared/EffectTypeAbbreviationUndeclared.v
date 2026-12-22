(** A type abbreviation with parameters whose body mentions [itree],
    [st S A := S -> itree ioE (S * A)], is declared in C++ like any other
    alias, and used by its name.
    Expected: [t] prints "xx" and answers 5. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module EffectTypeAbbreviationUndeclared.
Definition st (S A : Type) : Type := S -> itree ioE (S * A).

Definition tick : st nat unit := fun s => print "x" ;; Ret (S s, tt).

Definition t : itree ioE nat :=
  '(s, _) <- tick 3 ;; '(s, _) <- tick s ;; Ret s.
End EffectTypeAbbreviationUndeclared.

Crane Extraction "effect_type_abbreviation_undeclared" EffectTypeAbbreviationUndeclared.
