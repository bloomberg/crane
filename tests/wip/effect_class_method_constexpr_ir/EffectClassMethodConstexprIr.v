(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops with "a declaration
    reached the printer owing an undecided constexpr eligibility, owed by
    constexpr in ..log_nat".  An instance of a class whose method answers an
    action.  The C++ is right with the check off.
    Found by cranefuzz round 57 (hand probe in round 57).
    Expected: extracts; [t] prints "x". *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module EffectClassMethodConstexprIr.
Class Log (T : Type) := { log : T -> itree ioE unit }.
#[export] Instance log_nat : Log nat := { log n := print "x" }.

Definition t : itree ioE nat := log 1 ;; Ret 1.
End EffectClassMethodConstexprIr.

Crane Extraction "effect_class_method_constexpr_ir" EffectClassMethodConstexprIr.
