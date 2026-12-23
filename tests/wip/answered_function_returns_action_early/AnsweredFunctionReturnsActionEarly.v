(** Crane bug: wrong effects.  A polymorphic function answers a function
    [nat -> A], and is used at [A := itree ioE unit].  Calling the answered
    function gives an action, but the result is held as a function that
    performs it, and calls it for nothing: [t] prints "" and not "qq".
      crane::fn<void(uint64_t)> g = gen<crane::fn<std::monostate(..)>>(..);
      g(UINT64_C(1)); g(UINT64_C(2));
    At [A := itree ioE nat] it does not compile: "no viable conversion from
    'fn<crane::fn<unsigned long long (std::monostate)> (uint64_t)>' to
    'fn<uint64_t (uint64_t)>'".  With [itree ioE nat] written in place of
    [A], it is right.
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
