(** Crane bug, found moving qedb's driver into Rocq: an itree passed
    as an argument is performed before the call, as [when(b, probe())],
    so the event happens even when [b] is false (and an [int] is passed
    where [when] takes the tree).  In qedb's driver this would print the
    interactive prompt in script mode.  Expected: [prog false] performs
    nothing, [prog true] performs the event once.  Present at 8c32e821f. *)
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
     event (Ref (@Tock)) "probe()"].

Module ItreeArgumentPerformedEarly.
Definition when (b : bool) (t : itree probeE unit) : itree probeE unit := if b then t else Ret tt.
Definition prog (b : bool) : itree probeE unit := when b (embed (Tock 1)).
End ItreeArgumentPerformedEarly.

Crane Extraction "itree_argument_performed_early" ItreeArgumentPerformedEarly.
