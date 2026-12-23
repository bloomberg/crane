(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug, under [CRANE_CHECK_IR] only: extraction of [ob] fails with

      Crane IR check (control lowering): a lowered loop still makes a call of
      its own where it would be a turn

    Under [SharedVariant], [ob] is a method of [d] making three recursive
    calls, the first in the match of a pair inside a sum.  Without the check
    the C++ is right, but the method is left recursing on the C++ stack.  It
    passes without [SharedVariant], with two calls, or without [e], the
    module's other inductive.
    Found by cranefuzz (FZ_ADT).
    Expected: extracts, [ob] running on a frame stack; [t = 35]. *)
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
