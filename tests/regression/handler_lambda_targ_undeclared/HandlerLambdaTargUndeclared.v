(** An eta-expanded handler, inside a definition parameterised by a
    typeclass, passed to a combinator that applies it as a rank-2
    natural transformation.  Reduced from Vellvm's
    Semantics/InterpretationStack.v:60-90 (fused_local and siblings).

    [h : LocalE ~> stateT lenv (itree E)] keeps its quantifier: [h] is a
    deduced callable, [h T e] the call [h(std::type_identity<T2>{}, e)] (the
    index of [LocalE] is erased, so the variable is passed as a tag), and
    the handler passed for it is a generic lambda forwarding its type
    parameter, [[]<typename T>(std::type_identity<T>, LocalE x0_) { return
    handle_local_debug<_tcI0, LocalE, T>(x0_); }], so [h(e)]'s result is at
    [T2] with no conversion. *)

From Crane Require Import Extraction.
From Crane Require Import Mapping.Std Monads.ITreeReified.
From ITree Require Import ITree.
From ExtLib Require Import Structures.Monads.
Import ITree.Basics.Basics.Monads.

Variant LocalE : Type -> Type := | LGet : LocalE nat.
Definition lenv := nat.
Definition Big := (nat * nat)%type.

Class Params := { width : nat }.

Section S.
  Context {Pa : Params}.
  Context {E : Type -> Type}.

  Definition handle_local_debug : LocalE ~> stateT lenv (itree E) :=
    fun _ e => match e in LocalE T return stateT lenv (itree E) T with
               | LGet => fun s => Ret (s, s + width)
               end.

  Definition handle_local_stack (h : LocalE ~> stateT lenv (itree E))
    : LocalE ~> stateT lenv (itree E) := fun T e => h T e.

  Definition on_ls {T} (c : stateT lenv (itree E) T) : stateT Big (itree E) T :=
    fun b => ITree.bind (c (fst b)) (fun sa => Ret ((fst sa, snd b), snd sa)).
End S.

Section T.
  Context {Pa : Params}.

  Definition fused_local : LocalE ~> stateT Big (itree LocalE) :=
    fun T e => on_ls (handle_local_stack handle_local_debug T e).

  Definition use (n : nat) : itree LocalE (Big * nat) := fused_local _ LGet (n, n).
End T.

Module HandlerLambdaTargUndeclared.
  Definition go `{Params} (n : nat) := use n.
End HandlerLambdaTargUndeclared.

Crane Extraction "handler_lambda_targ_undeclared" HandlerLambdaTargUndeclared.
