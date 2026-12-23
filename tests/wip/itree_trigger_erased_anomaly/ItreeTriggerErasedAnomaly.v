(** Crane bug: extraction stops with 'Anomaly "Crane: the type constructor
    crane::obj has no template name"'.  An event is performed by the ITree
    library's [trigger] instead of [embed], which the effects library uses and
    which is extracted.  The recursive call [trigger (Call k)] of [rec] is
    refused in the same way (under [CRANE_CHECK_IR=1], by the check that
    binders agree), where [call k] and [rec-fix] are extracted.
    Found by cranefuzz round 59 (hand probe).
    Expected: extracts and compiles; [t] prints "a" and a newline
    and answers 1, [t_rec] prints nothing and answers 4. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Recursion.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ItreeTriggerErasedAnomaly.
Definition t : itree ioE nat := trigger (PrintEndline "a") ;; Ret 1.

Definition count (n : nat) : itree ioE nat :=
  rec (fun n : nat =>
    match n with
    | O => Ret 1
    | S k => x <- trigger (Call k) ;; Ret (x + 1)
    end) n.

Definition t_rec : itree ioE nat := count 3.
End ItreeTriggerErasedAnomaly.

Crane Extraction "itree_trigger_erased_anomaly" ItreeTriggerErasedAnomaly.
