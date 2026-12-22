(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the check that
    binders agree.  A polymorphic function's result type is an abbreviation of
    a state monad over actions, [st A := nat -> itree ioE (A * nat)].  With
    [nat] in place of [A], with [itree ioE A], or in a pure program, the check
    accepts.  The C++ is right with the check off.
    Next to [effect_type_abbreviation_undeclared], which is not polymorphic.
    Found by cranefuzz round 58 (FZ_EFFX).
    Expected: extracts; [t] prints nothing and answers 4. *)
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
