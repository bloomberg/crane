(** An action that is a polymorphic function over-applied through a type
    abbreviation: [sret 1 3], where [sret : A -> st A] and
    [st A := nat -> itree ioE (A * nat)].  The type of the call is read
    through the abbreviation at the instantiated [A], so the bound pair is
    [nat * nat], not one at [sret]'s own type variable, and the binder check
    under [CRANE_CHECK_IR] accepts it.  [t] prints nothing and answers 4. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module EffectStateAbbreviationBinderIr.
Definition st (A : Type) : Type := nat -> itree ioE (A * nat).

Definition sret {A : Type} (x : A) : st A := fun s => Ret (x, s).

Definition t : itree ioE nat := '(a, b) <- sret 1 3 ;; Ret (a + b).
End EffectStateAbbreviationBinderIr.

Crane Extraction "effect_state_abbreviation_binder_ir" EffectStateAbbreviationBinderIr.
