(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Under [SharedVariant], [ob] is a method of [d] making three recursive
    calls, the first in the match of a pair inside a sum.  The frame saved
    across that call keeps [x] and [y], which what follows the sum's operand
    passes on to the calls after it, as pointers; kept as copies, the next
    frame would point into a handler's local, and [ob] was left recursing on
    the C++ stack.  Found by cranefuzz (FZ_ADT).  [t = 35]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
Set Crane SharedVariant.

Module LoopifyMethodPairMatchCallIr.

Inductive e : Type := E : nat -> e.

Inductive d : Type := D0 : d | D2 : (d * d)%type -> d -> d -> d.

Fixpoint ob (t : d) : nat :=
  match t with
  | D0 => 2
  | D2 p x y => ((let (a, b) := p in 1 + ob b) * 3 + ob x) * 3 + ob y
  end.

Definition t : nat := ob (D2 (D0, D0) D0 D0).

End LoopifyMethodPairMatchCallIr.

Crane Extraction "loopify_method_pair_match_call_ir" LoopifyMethodPairMatchCallIr.
