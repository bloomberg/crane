(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Crane (at 3f4c059a5), native stack: a closure that captures a wide
    record by value is built in the native frame of the function that
    passes it on, and stays there while the callee runs, although
    [crane::fn] also holds it on the heap.  sizeof(wide) is 832 here.
    A recursion that builds such a closure once a level pays the record's
    size once a level.  Bytes a level, and the deepest [n] that runs, at
    -O2 with an 8 MB stack:
      [t]: [levels] captures [w] ([=, w = w])                     1,521, 5,502
      [u]: [w] captured once, by [step]; but [step] is a [F &&]
           whose type is the lambda, so [=] copies the lambda, and
           [w] in it, into the closure of every level             1,617, 5,175
      [v]: the same with [step] in a record, a [crane::fn]           800, 10,456
    Expected: [u] like [v] (capture a function parameter as a
    [crane::fn], or by reference where the closure does not outlive the
    call), and [t] without the copy that [crane::fn] then moves from.

    A model of qedb's [Typed/Resolve.v] [resolve_n] and
    [Backend/Collection.v] [compile_collection], where the record is the
    catalog, 12,416 bytes, copied at several frames of a level.  [t n], [u n]
    and [v n] are [n + 4]. *)
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Set Crane Loopify.
Module WideCaptureFrame.
  (* A wide state, as a database catalog is: 26 lists. *)
  Record wide := { f0 : list nat; f1 : list nat; f2 : list nat; f3 : list nat; f4 : list nat; f5 : list nat; f6 : list nat; f7 : list nat; f8 : list nat; f9 : list nat; f10 : list nat; f11 : list nat; f12 : list nat; f13 : list nat; f14 : list nat; f15 : list nat; f16 : list nat; f17 : list nat; f18 : list nat; f19 : list nat; f20 : list nat; f21 : list nat; f22 : list nat; f23 : list nat; f24 : list nat; f25 : list nat }.

  Inductive query := Leaf : nat -> query | Nest : query -> query | Pair : query -> query -> query.

  (* [walk] resolves what is directly in a query, [rq] what is nested. *)
  Fixpoint walk (rq : query -> nat) (w : wide) (q : query) : nat :=
    match q with
    | Leaf n => n + length (f0 w)
    | Nest q1 => S (rq q1)
    | Pair a b => walk rq w a + walk rq w b
    end.

  (* The recursion of qedb's [Typed/Resolve.v] [resolve_n]: the closure
     captures [w]. *)
  Fixpoint levels (n : nat) (w : wide) (q : query) : nat :=
    match n with
    | O => 0
    | S m => walk (levels m w) w q
    end.

  (* The same function, [w] captured once, outside the recursion. *)
  Section Once.
    Variable step : (query -> nat) -> query -> nat.
    Fixpoint levels_by (n : nat) (q : query) : nat :=
      match n with
      | O => 0
      | S m => step (levels_by m) q
      end.
  End Once.
  Definition levels_once (n : nat) (w : wide) (q : query) : nat :=
    levels_by (fun rq q0 => walk rq w q0) n q.

  (* And with [step] in a record: a [crane::fn], one reference. *)
  Record stepper := { step_of : (query -> nat) -> query -> nat }.
  Fixpoint levels_ref (e : stepper) (n : nat) (q : query) : nat :=
    match n with
    | O => 0
    | S m => step_of e (levels_ref e m) q
    end.

  Definition start : wide :=
    {| f0 := [1; 2; 3]; f1 := []; f2 := []; f3 := []; f4 := []; f5 := []; f6 := []; f7 := []; f8 := []; f9 := []; f10 := []; f11 := []; f12 := []; f13 := []; f14 := []; f15 := []; f16 := []; f17 := []; f18 := []; f19 := []; f20 := []; f21 := []; f22 := []; f23 := []; f24 := []; f25 := [] |}.
  Fixpoint nest (n : nat) (q : query) : query := match n with O => q | S m => nest m (Nest q) end.
  Definition t (n : nat) : nat := levels (S n) start (nest n (Leaf 1)).
  Definition u (n : nat) : nat := levels_once (S n) start (nest n (Leaf 1)).
  Definition v (n : nat) : nat := levels_ref {| step_of := fun rq q0 => walk rq start q0 |} (S n) (nest n (Leaf 1)).
End WideCaptureFrame.
Crane Extraction "wide_capture_frame" WideCaptureFrame.
