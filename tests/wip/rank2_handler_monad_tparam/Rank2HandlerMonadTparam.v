(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [Mem.handle] is generic in a monad [M : Type -> Type] that only its
    rank-2 handler parameter and its result type mention (a variant of
    [rank2_promoted_field_slot]).  C++ cannot deduce [M] (a template
    template parameter) from a generic lambda, so a call must write it.

    The call's reading now fills [M] from the expected result, as it does
    an event family ({!Core_plan.Elaborate.resolve_from_context}), and the
    call is written [handle<_tcI0, std::optional>(...)]: without
    [CRANE_CHECK_IR] the test compiles and passes.  Under [CRANE_CHECK_IR]
    the typed-fit check of [fused]'s argument to [on_mem] still fails: the
    value type of the call [handle (memM_interp)] is
    [stateT<StateV<key>, tc(erased), nat>], [M] erased, against the slot's
    [stateT<StateV<key>, tc(option), nat>] (verdict [recover]).  The
    call's typed result is built from an instantiation that does not see
    the resolved [M]; the written template arguments do. *)

From Crane Require Import Mapping.NatInt.
From Crane Require Extraction.

Module Rank2HandlerMonadTparam.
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
      Definition handle {M : Type -> Type} (h : forall T, memM T -> stateT state M T)
        : stateT state M nat :=
        fun s => h nat (Mget (fun s => Mret (ticks s))) s.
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

      Definition fused : stateT FusedS option nat :=
        on_mem (handle (@memM_interp _)).
    End Fused.
  End Stack.
  Import Stack.

  Instance NatParams : Params := {| key := nat; key0 := 0 |}.

  Definition start : FusedS := ({| mem := 0; ticks := 3 |}, 7).

  Definition read_ticks : nat :=
    match fused start with Some (_, n) => n | None => 0 end.
End Rank2HandlerMonadTparam.

Crane Extraction "rank2_handler_monad_tparam" Rank2HandlerMonadTparam.
