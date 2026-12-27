(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug: a match on an event [e : cntE T] has a branch per answer type,
    and C++ compiles each at every [T] the function is used at.  Only a branch
    answering [unit] was guarded: [Rd : cntE nat] converted its [nat] to [T]
    outright, so a handler used at [unit] did not compile ("no matching
    conversion ... to std::monostate").  A function used at one answer only
    hid it. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Crane Require Import Monad.ITree.
From ITree Require Import ITree Events.State.
Import ITree.Basics.Basics.Monads.
Import ITreeNotations.
Local Open Scope itree_scope.
Module HandlerDeadAnswerBranch.
  Variant cntE : Type -> Type := Tick : cntE unit | Rd : cntE nat | Zero : cntE bool.
  Variant voidE : Type -> Type := .

  (** The answer itself. *)
  Definition answer : cntE ~> itree voidE :=
    fun _ e => match e with Tick => Ret tt | Rd => Ret 3 | Zero => Ret false end.
  Definition use_answer : itree voidE nat :=
    answer _ Tick ;; b <- answer _ Zero ;; n <- answer _ Rd ;; Ret (if b : bool then 0 else n).

  (** The answer inside a pair. *)
  Definition count : cntE ~> stateT nat (itree voidE) :=
    fun _ e s =>
      match e with Tick => Ret (s + 1, tt) | Rd => Ret (s, s) | Zero => Ret (s, Nat.eqb s 0) end.
  Definition use_count : itree voidE (nat * nat) :=
    '(s, _) <- count _ Tick 3 ;; '(s, b) <- count _ Zero s ;;
    if b : bool then Ret (0, 0) else count _ Rd s.

  (** No monad. *)
  Definition pure {T} (e : cntE T) (n : nat) : T :=
    match e with Tick => tt | Rd => n + 1 | Zero => Nat.eqb n 0 end.
  Definition use_pure (n : nat) : nat :=
    match pure Tick n with tt => if pure Zero n then 7 else pure Rd n end.
End HandlerDeadAnswerBranch.
Crane Extraction "handler_dead_answer_branch" HandlerDeadAnswerBranch.
