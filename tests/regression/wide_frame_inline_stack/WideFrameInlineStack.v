(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug (fixed), native stack: Loopify's explicit stack is a
    [crane::small_vector<_frame>], which kept its first 32 frames inline
    whatever their size.  [run]'s frame saves a [state], a record of records
    by value (262,152 bytes), so one call of [run] needed over 8 MB of native
    stack, even at [depth = 0]: segmentation fault.  (With a [state] of
    32,776 bytes a call took 1.1 MB at -O2 and ran.)  Expected: a bound on
    the inline bytes, wide frames on the heap; [t 6] is 7.

    qedb: [Cli/Driver.v] [run_client_at] rewritten so that it is one loop
    took 3.8 MB of native stack for its first call ([client_state] is
    43,392 bytes), against 0.68 MB a level as native recursion. *)
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Set Crane Loopify.
Module WideFrameInlineStack.
  Record r0 := { a0 : list nat; b0 : list nat; c0 : list nat; d0 : list nat; e0 : list nat; f0 : list nat; g0 : list nat; h0 : list nat }.
  Record r1 := { a1 : r0; b1 : r0; c1 : r0; d1 : r0 }.
  Record r2 := { a2 : r1; b2 : r1; c2 : r1; d2 : r1 }.
  Record r3 := { a3 : r2; b3 : r2; c3 : r2; d3 : r2 }.
  Record r4 := { a4 : r3; b4 : r3; c4 : r3; d4 : r3 }.
  Record r5 := { a5 : r4; b5 : r4; c5 : r4; d5 : r4 }.
  Definition z0 : r0 := {| a0 := []; b0 := []; c0 := []; d0 := []; e0 := []; f0 := []; g0 := []; h0 := [] |}.
  Definition z1 : r1 := {| a1 := z0; b1 := z0; c1 := z0; d1 := z0 |}.
  Definition z2 : r2 := {| a2 := z1; b2 := z1; c2 := z1; d2 := z1 |}.
  Definition z3 : r3 := {| a3 := z2; b3 := z2; c3 := z2; d3 := z2 |}.
  Definition z4 : r4 := {| a4 := z3; b4 := z3; c4 := z3; d4 := z3 |}.
  Definition z5 : r5 := {| a5 := z4; b5 := z4; c5 := z4; d5 := z4 |}.
  Record state := { n : nat; big : r5 }.

  Definition join (s : state) (r : state) : state := {| n := n s + n r; big := big s |}.

  Fixpoint run (depth : nat) (s : state) : state :=
    match depth with
    | O => s
    | S d => join s (run d {| n := n s; big := big s |})
    end.

  Definition t (depth : nat) : nat := n (run depth {| n := 1; big := z5 |}).
End WideFrameInlineStack.
Crane Extraction "wide_frame_inline_stack" WideFrameInlineStack.
