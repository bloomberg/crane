(** Crane bug: extraction stops with 'Anomaly "a type mapped to nothing reached
    the printer: Crane.Effect.IO.ioE"'.  In a function argument, a local function named by
    a [let] answers an action answering a function, and is called twice.
    Called once, or in the body of a definition instead of a function argument,
    it is extracted.
    Found by cranefuzz round 58 (FZ_EFFX).
    Expected: extracts and compiles; [t] prints nothing and
    answers 9. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ClosureLocalFunctionAnsweringFunctionAnomaly.
Definition run (f : nat -> itree ioE (nat -> nat)) : itree ioE nat :=
  g <- f 1 ;; Ret (g 2).

Definition t : itree ioE nat :=
  run (fun h =>
    let g : nat -> itree ioE (nat -> nat) := fun x => Ret (fun _ => x) in
    g 0 ;; g 9).
End ClosureLocalFunctionAnsweringFunctionAnomaly.

Crane Extraction "closure_local_function_answering_function_anomaly" ClosureLocalFunctionAnsweringFunctionAnomaly.
