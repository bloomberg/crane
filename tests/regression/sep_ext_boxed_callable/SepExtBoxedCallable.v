(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Boxed callables read in a later file than the one that stores them.
    Nothing in this file sees how they were boxed, so a read at a concrete
    two-argument signature has no producer to inspect: a callable is
    recovered by the tolerant caster whenever the signature read differs
    from the one a boxed callable is stored under, so the read is right
    whatever stored it.  Each read here is through the dependent pair or
    the record field, directly, through a local and passed to a function
    taking the signature.

    The pair's type is in [Specif], extracted to a file of its own.  This
    file destructures the pair without writing its type, so it does not
    name [Specif]; generation planned the file as naming it, which
    CRANE_CHECK_IR reported ("written files"). *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From CraneTestsRegression Require Import sep_ext_boxed_callable.BoxedProducer.

Definition app2 (g : nat -> nat -> nat) (a b : nat) : nat := g a b.

Definition direct : nat :=
  match adder with
  | existT _ true f => f 1 2
  | existT _ false n => n
  end.

Definition passed_via_let : nat :=
  match adder with
  | existT _ true f => let g : nat -> nat -> nat := f in app2 g 3 4
  | existT _ false n => n
  end.

Definition passed_via_field : nat :=
  match held with
  | mk true f => app2 f 5 6
  | mk false n => n
  end.

Definition results : nat * nat * nat := (direct, passed_via_let, passed_via_field).

Crane Separate Extraction results.
