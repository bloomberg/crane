(** Crane bug: compile error, "no matching function for call to 'pick'".  An
    action answering [unit] that is held by a variable is passed to a
    polymorphic function next to one written in place.  The variable is a
    [crane::fn<void(..)>], and the function, at the type argument
    [crane::fn<std::monostate(..)>], takes that:
      pick<crane::fn<std::monostate(std::monostate)>>(true, std::move(w), ..)
    For a parameter in place of a [let] ([t_param]) only [CRANE_CHECK_IR=1]
    stops, in the typed fit check.  At [nat] both are right.
    This compiled at c1263ade3, before the fix of
    [unit_action_container_polymorphic_call].
    Found by cranefuzz round 59 (FZ_EFFX).
    Expected: compiles; [t] prints "a" and answers 1, [t_param]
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
