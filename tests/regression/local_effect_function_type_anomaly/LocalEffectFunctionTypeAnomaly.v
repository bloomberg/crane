(** A local function, named by a [let] and called twice, answers
    [itree ioE nat]: it is typed by the answer, the event type [ioE] having
    no C++ type.
    Next to [local_effect_function_specialization], which answers [unit].
    Expected: [t] prints "xx" and answers 5. *)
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
