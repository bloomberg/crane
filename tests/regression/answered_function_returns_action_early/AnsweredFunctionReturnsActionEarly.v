(** A polymorphic function answers a function [nat -> A], and is used at
    [A := itree ioE unit].  Calling the answered function gives an action, held
    suspended and performed once for each time it is run, not when it is
    built.
    Found by cranefuzz round 59 (hand probe).
    Expected: [t] prints "qq" and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module AnsweredFunctionReturnsActionEarly.
Definition gen {A : Type} (d : A) (n : nat) : itree ioE (nat -> A) :=
  Ret (fun _ => d).

Definition t : itree ioE nat := g <- gen (print "q") 2 ;; g 1 ;; g 2 ;; Ret 1.
End AnsweredFunctionReturnsActionEarly.

Crane Extraction "answered_function_returns_action_early" AnsweredFunctionReturnsActionEarly.
