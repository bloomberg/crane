(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Two-argument callables stored where their type is erased -- as a
    dependent pair's second component and in a record field -- are boxed
    whole, as one curried callable from box to box.  Each is read back
    directly, through a local, and through the field, both one argument at
    a time and passed where the two-argument signature is expected.  A read
    at that signature is recovered by the tolerant caster whatever stored
    the callable, so no read here depends on seeing the box being built;
    under CRANE_CHECK_IR a direct cast at such a signature is a violation
    ([Cpp_passes.Erasure.check_boxed_callable_reads]). *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.

Module BoxedCallableEvidence.
  Definition T (b : bool) : Type := if b then nat -> nat -> nat else nat.

  Definition adder : {b : bool & T b} := existT T true (fun x y => x + y * 2).

  (* Read back through a match on the index. *)
  Definition direct : nat :=
    match adder with
    | existT _ true f => f 1 2
    | existT _ false n => n
    end.

  (* Through a let-bound binder. *)
  Definition via_let : nat :=
    let p := adder in
    match p with
    | existT _ true f => let g := f in g 3 4
    | existT _ false n => n
    end.

  Record holder := mk { tag : bool; payload : T tag }.

  Definition held : holder := mk true (fun x y => x * 10 + y).

  (* Through a record field. *)
  Definition via_field : nat :=
    match held with
    | mk true f => f 5 6
    | mk false n => n
    end.
  Definition app2 (g : nat -> nat -> nat) (a b : nat) : nat := g a b.

  (* Passed where a two-argument function is expected. *)
  Definition passed_direct : nat :=
    match adder with
    | existT _ true f => app2 f 1 2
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
End BoxedCallableEvidence.

Crane Extraction "boxed_callable_evidence" BoxedCallableEvidence.
