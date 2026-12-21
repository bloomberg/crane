(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** An effectful function of a module's eponymous inductive is a method of
    that inductive's struct.  Its result bound and never read must still run
    it: the effect test took a method call as free of effects where a plain
    call of the same function was not, and Dead_stores dropped the call with
    the variable. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
Local Open Scope pstring_scope.

Module MethodEffectDropped.

  Module Counter.
    Inductive counter : Type := Make : nat -> counter.

    (** Prints its label and answers the counter's value. *)
    Definition announce (c : counter) (label : string) : itree ioE nat :=
      match c with Make n => print_endline label ;; Ret n end.
  End Counter.

  (** The same as a plain function. *)
  Definition announce_plain (label : string) (c : Counter.counter) : itree ioE nat :=
    match c with Counter.Make n => print_endline label ;; Ret n end.

  Definition unused_method (c : Counter.counter) : itree ioE unit :=
    _ <- Counter.announce c "method" ;;
    Ret tt.

  Definition unused_plain (c : Counter.counter) : itree ioE unit :=
    _ <- announce_plain "plain" c ;;
    Ret tt.

  Definition ordered (c : Counter.counter) : itree ioE nat :=
    x <- Counter.announce c "first" ;;
    y <- Counter.announce c "second" ;;
    Ret (y - x).

End MethodEffectDropped.

Crane Extraction "method_effect_dropped" MethodEffectDropped.
