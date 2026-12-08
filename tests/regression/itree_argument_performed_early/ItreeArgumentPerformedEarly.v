(** Regression, found moving qedb's driver into Rocq: an itree passed as
    an argument was performed before the call, as [when(b, probe())], so
    the event happened even when [b] was false, and [when] took a
    [std::monostate].  A parameter whose type is an action now takes it
    suspended: [when] takes a callable it runs only when [b] is true, and
    each argument there is a lambda.  [prog false] performs nothing,
    [prog true] performs the event once, and [rep n] performs it [n]
    times. *)
From Corelib Require Import PrimString.
From Crane Require Import Extraction Mapping.Std Monads.ITree Mapping.Descriptor Mapping.Cpp.
From Stdlib Require Import List.
Import ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Inductive probeE : Type -> Type :=
| Tick : probeE unit
| Tock : nat -> probeE unit.
#[export] Instance probeE_mapping (X : Type) : TypeMapping (probeE X) :=
  event_family ["probe_itree_argument_performed_early.h"]
    [event (Ref (@Tick)) "probe()";
     event (Ref (@Tock)) "probe_with(%a0)"].

Module ItreeArgumentPerformedEarly.
Definition when (b : bool) (t : itree probeE unit) : itree probeE unit := if b then t else Ret tt.
Definition prog (b : bool) : itree probeE unit := when b (embed (Tock 1)).
Fixpoint rep (n : nat) (t : itree probeE unit) : itree probeE unit :=
  match n with O => Ret tt | S n => t ;; rep n t end.
Definition prog_rep (n : nat) : itree probeE unit := rep n (embed Tick).
End ItreeArgumentPerformedEarly.

Crane Extraction "itree_argument_performed_early" ItreeArgumentPerformedEarly.
