(** An action answering [unit] that is held by a variable, or is a parameter
    ([t_param]), is passed to a polymorphic function next to one written in
    place.  All are [crane::fn<std::monostate()>].
    Found by cranefuzz round 59 (FZ_EFFX).
    Expected: [t] prints "a" and answers 1, [t_param]
    prints "aa" and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module UnitActionVariablePolymorphicArgument.
Definition pick {A : Type} (c : bool) (x y : A) : A := if c then x else y.

Definition t : itree ioE nat :=
  let w : itree ioE unit := print "a" in pick true w (Ret tt) ;; Ret 1.

Definition id {A : Type} (x : A) : A := x.
Definition twice (m : itree ioE unit) : itree ioE unit := id m ;; id m.
Definition t_param : itree ioE nat := twice (print "a") ;; Ret 1.
End UnitActionVariablePolymorphicArgument.

Crane Extraction "unit_action_variable_polymorphic_argument" UnitActionVariablePolymorphicArgument.
