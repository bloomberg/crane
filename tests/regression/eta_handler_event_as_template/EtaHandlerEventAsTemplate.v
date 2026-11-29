(** A natural transformation passed as a higher-order argument is
    eta-expanded at the call site ([run base]).  Vellvm has the same
    construct via src/rocq/Semantics/InterpretationStack.v:79
    (fused_intrinsic).

    [run]'s [h] keeps its quantifier: it is a deduced [F0 &&] called with
    the tag of the index it is applied at, [h(std::type_identity<T2>{},
    e)(s)], and [base] passed for it is the generic lambda
    [[]<typename T>(std::type_identity<T>, AE x0_) { return base<T1,
    T>(x0_); }], which forwards the index [base]'s result alone names. *)

From Crane Require Import Extraction.
From Crane Require Import Mapping.Std Monads.ITreeReified.
From ITree Require Import ITree Basics.Basics.
Import ITree.Basics.Basics.Monads.

Variant AE : Type -> Type := A0 : AE nat.
Variant FailE : Type -> Type := Throw : unit -> FailE void.

Definition st := nat.

Module M.
  Section S.
    Context {E} `{FailE -< E}.

    Definition base : AE ~> stateT st (itree E) :=
      fun _ e => match e with A0 => fun s => Ret (s, s) end.

    (* Takes the handler as a higher-order argument, so [base] is
       eta-expanded into a generic lambda at the call site. *)
    Definition run (h : AE ~> stateT st (itree E)) : AE ~> stateT st (itree E) :=
      fun T e s => h T e s.

    Definition fused : AE ~> stateT st (itree E) :=
      fun T e => run base T e.
  End S.

  Definition use (n : nat) : itree FailE (nat * nat) := fused nat A0 n.
End M.
Crane Extraction "eta_handler_event_as_template" M.
