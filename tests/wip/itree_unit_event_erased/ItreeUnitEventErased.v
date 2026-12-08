(** Crane bug, found moving qedb's driver into Rocq: a nullary event
    answering [unit], performed through [embed], extracts to a function
    with an empty body ([void tick() {}]), so the event never happens.
    Binding a nullary [bool] event's result and ignoring it also drops
    the call.  Expected: [tick] performs [probe()] once.
    Present at 8c32e821f. *)
From Corelib Require Import PrimString.
From Crane Require Import Extraction Mapping.Std Monads.ITree Mapping.Descriptor Mapping.Cpp.
From Stdlib Require Import List.
Import ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Inductive probeE : Type -> Type :=
| Tick : probeE unit
| Tock : nat -> probeE unit.
#[export] Instance probeE_mapping (X : Type) : TypeMapping (probeE X) :=
  event_family ["probe_itree_unit_event_erased.h"]
    [event (Ref (@Tick)) "probe()";
     event (Ref (@Tock)) "probe()"].

Module ItreeUnitEventErased.
Definition tick : itree probeE unit := embed Tick.
End ItreeUnitEventErased.

Crane Extraction "itree_unit_event_erased" ItreeUnitEventErased.
