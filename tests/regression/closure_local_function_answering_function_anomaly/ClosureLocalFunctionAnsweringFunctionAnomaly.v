(** A local function named by a [let], annotated with an event family
    ([itree ioE (nat -> nat)]), in a function argument and called twice: the
    annotation fixes the family, read at its eta-expansion ([ioE _]) as every
    declared type spells it, so the binding's type is closed and no type
    parameter of the binding's own is left for the lifted helper to take
    [ioE] at.  [t] prints nothing and answers 9. *)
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
