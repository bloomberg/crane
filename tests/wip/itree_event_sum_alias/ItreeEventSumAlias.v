(** Crane bug, found moving qedb's driver into Rocq: a named sum of mapped event
    families (each an [event_family] mapping, so its C++ type is empty), [Definition bothE := aE +' bE], extracts to an invalid alias
    [using bothE = Sum1<, Sum1<...>>] with empty template arguments, which
    does not compile wherever the alias is emitted.  qedb works around it
    with [Crane Extract Skip] on the alias.  Expected: the alias is either
    skipped automatically or spelled validly; [m = 1].
    Present at 8c32e821f. *)
From Corelib Require Import PrimString.
From Crane Require Import Extraction Mapping.Std Mapping.NatInt Monads.ITree Mapping.Descriptor Mapping.Cpp.
From Stdlib Require Import List.
Import ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Inductive aE : Type -> Type := A : aE nat.
Inductive bE : Type -> Type := B : bE nat.
#[export] Instance aE_mapping (X : Type) : TypeMapping (aE X) :=
  event_family [] [event (Ref (@A)) "1"].
#[export] Instance bE_mapping (X : Type) : TypeMapping (bE X) :=
  event_family [] [event (Ref (@B)) "2"].
Definition bothE := aE +' bE.

Module ItreeEventSumAlias.
Definition m : nat := 1.
Definition uses : itree bothE nat := trigger (inl1 A).
End ItreeEventSumAlias.

Crane Extraction "itree_event_sum_alias" ItreeEventSumAlias.
