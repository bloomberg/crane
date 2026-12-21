(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A handler at a type mentioning a class's [Type] field, passed where a
    quantifier is expected, from a scope whose own type never names the
    instance (Vellvm's [fused_intrinsic]).  [memM_interp] is eta-expanded
    into a type abstraction at [handle]'s parameter, [forall T, memM T ->
    stateT state option T], whose [state] is [PrimsV]'s field; [fused]'s type hides [state]
    behind [FusedS], so nothing in its scope says which instance [state]
    belongs to, and the generic lambda must not spell it as the file-scope
    [state] alias. *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.

Module Rank2PromotedFieldSlot.
  Class Params := { key : Type; key0 : key }.

  Definition stateT (S : Type) (M : Type -> Type) (A : Type) : Type := S -> M (S * A)%type.

  Class St {P : Params} := { state : Type; initial : state; touch : state -> state }.

  Class Prims {P : Params} := { mm_state :: St; cost : nat }.

  Inductive memS (S X : Type) : Type :=
  | Mret : X -> memS S X
  | Mget : (S -> memS S X) -> memS S X
  | Mput : S -> memS S X -> memS S X
  | Mfail : memS S X.
  Arguments Mret {S X}.
  Arguments Mget {S X}.
  Arguments Mput {S X}.
  Arguments Mfail {S X}.

  Section MemM.
    Context {P : Params} {S : St}.
    Definition memM := memS state.
  End MemM.

  Section Impl.
    Context {P : Params}.
    Record StateV := { mem : key; ticks : nat }.
    Instance StV : St := {| state := StateV; initial := {| mem := key0; ticks := 0 |};
      touch := fun s => {| mem := mem s; ticks := S (ticks s) |} |}.
    Instance PrimsV : Prims := {| mm_state := StV; cost := 1 |}.
  End Impl.

  Module Mem.
    Section Handlers.
      Context {P : Params}.
      Existing Instance PrimsV.

      Fixpoint memM_interp {T} (m : memM T) : stateT state option T :=
        fun s => match m with
        | Mret x => Some (s, x)
        | Mfail => None
        | Mget k => memM_interp (k s) s
        | Mput s' k => memM_interp k (touch s')
        end.

      (** [h] at two types: the ticks, then a touch. *)
      Definition handle (h : forall T, memM T -> stateT state option T)
        : stateT state option (nat * unit) :=
        fun s =>
          match h nat (Mget (fun s => Mret (ticks s))) s with
          | Some (s', n) =>
              match h unit (Mget (fun s => Mput s (Mret tt))) s' with
              | Some (s'', u) => Some (s'', (n, u))
              | None => None
              end
          | None => None
          end.
    End Handlers.
  End Mem.
  Import Mem.

  Module Stack.
    Section Fused.
      Context {P : Params}.
      Existing Instance PrimsV.

      Definition FusedS := (state * nat)%type.

      Definition on_mem {T} (f : stateT state option T) : stateT FusedS option T :=
        fun '(m, n) => match f m with Some (m', r) => Some ((m', n), r) | None => None end.

      Definition fused : stateT FusedS option (nat * unit) :=
        on_mem (handle (@memM_interp _)).
    End Fused.
  End Stack.
  Import Stack.

  Instance NatParams : Params := {| key := nat; key0 := 0 |}.

  Definition start : FusedS := ({| mem := 0; ticks := 3 |}, 7).

  Definition read_ticks : nat :=
    match fused start with Some (_, (n, _)) => n | None => 0 end.

  Definition touched_ticks : nat :=
    match fused start with Some ((s, _), _) => ticks s | None => 0 end.
End Rank2PromotedFieldSlot.

Crane Extraction "rank2_promoted_field_slot" Rank2PromotedFieldSlot.
