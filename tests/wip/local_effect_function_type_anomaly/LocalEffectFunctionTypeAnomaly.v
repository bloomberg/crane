(** Crane bug: extraction stops with 'Anomaly "a type mapped to nothing reached
    the printer: Crane.Effect.IO.ioE"'.  A local function, named by a [let] and
    called twice, answers [itree ioE nat].  Under [CRANE_CHECK_IR=1] the message
    is "a declaration reached the printer owing an undecided constexpr
    eligibility, owed by constexpr in t_crane_f".  When the function answers
    [itree ioE unit] it is extracted, to C++ that does not compile
    (local_effect_function_specialization).
    Found by cranefuzz round 57 (hand probe in round 57).
    Expected: extracts and compiles; [t] prints "xx" and answers 5. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module LocalEffectFunctionTypeAnomaly.
Definition t : itree ioE nat :=
  let f := fun n : nat => print "x" ;; Ret n in
  x <- f 2 ;; y <- f 3 ;; Ret (x + y).
End LocalEffectFunctionTypeAnomaly.

Crane Extraction "local_effect_function_type_anomaly" LocalEffectFunctionTypeAnomaly.
