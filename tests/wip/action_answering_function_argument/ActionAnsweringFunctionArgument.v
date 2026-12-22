(** Crane bug: compile error, "no viable conversion from '(lambda ..)' to
    'crane::fn<unsigned long long (crane::obj)>'".  A polymorphic [ap] takes an
    action that answers a function [A -> B] and applies it in a second bind.
    Its C++ binds the answer at an erased argument type:
      crane::fn<B(crane::obj)> g = f(std::monostate{});
    The same at [nat], or with [y : A] in place of the second action,
    compiles.
    Found by cranefuzz round 57 (hand probe in round 57).
    Expected: compiles; [t] prints "xy" and answers 3. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ActionAnsweringFunctionArgument.
Definition ap {A B : Type} (f : itree ioE (A -> B)) (x : itree ioE A) : itree ioE B :=
  g <- f ;; y <- x ;; Ret (g y).

Definition t : itree ioE nat := ap (print "x" ;; Ret S) (print "y" ;; Ret 2).
End ActionAnsweringFunctionArgument.

Crane Extraction "action_answering_function_argument" ActionAnsweringFunctionArgument.
