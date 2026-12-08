(** Regression, found moving qedb's driver into Rocq: an event family's
    constructor was taken for a pure value, so a nullary event answering
    [unit] in tail position of a [void] function was dropped
    ([void tick() {}]), and a nullary [bool] event whose result was bound
    and ignored was dropped with its binding.  An event's text is the C++
    performing it, so it is now kept as a statement: [tick] performs
    [probe()] once, [ask] performs [probe_bool()] once. *)
From Corelib Require Import PrimString.
From Crane Require Import Extraction Mapping.Std Monads.ITree Mapping.Descriptor Mapping.Cpp.
From Stdlib Require Import List.
Import ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Inductive probeE : Type -> Type :=
| Tick : probeE unit
| Tock : nat -> probeE unit
| Ask : probeE bool.
#[export] Instance probeE_mapping (X : Type) : TypeMapping (probeE X) :=
  event_family ["probe_itree_unit_event_erased.h"]
    [event (Ref (@Tick)) "probe()";
     event (Ref (@Tock)) "probe()";
     event (Ref (@Ask)) "probe_bool()"].

Module ItreeUnitEventErased.
Definition tick : itree probeE unit := embed Tick.
Definition ask : itree probeE unit := _ <- embed Ask ;; Ret tt.
End ItreeUnitEventErased.

Crane Extraction "itree_unit_event_erased" ItreeUnitEventErased.
