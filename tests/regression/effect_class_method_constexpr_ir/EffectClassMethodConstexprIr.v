(** An instance of a class whose method answers an action: the method
    performs it at each call, and is no [constexpr] value.
    Expected: extracts under [CRANE_CHECK_IR]; [t] prints "x". *)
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
