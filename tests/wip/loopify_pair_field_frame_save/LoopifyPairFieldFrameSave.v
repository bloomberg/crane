(** Crane bug, under [CRANE_CHECK_IR] only: extraction of [size] fails with
      Crane IR check (frame save): a frame save the plan decides keeps a
      local the C++ reading would move
    [Loopify]; two calls on the halves of a pair field, bound by a [let],
    then two on other fields.  With one other field, or the pair matched in
    the constructor's pattern, the check accepts.  The C++ is right without
    the check.
    Same message as [loopify_frame_save_captured_list], which needs a list
    captured by an inner fixpoint; here there is no closure.
    Found by cranefuzz round 55 (FZ_ADT).
    Expected: extracts; [t = 4]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Module LoopifyPairFieldFrameSave.
Inductive p : Type := L : p | N : p * p -> p -> p -> p.

Fixpoint size (t : p) : nat :=
  match t with
  | L => 1
  | N q r s => (let (a, b) := q in size a + size b) + size r + size s
  end.

Definition t : nat := size (N (L, L) L L).
End LoopifyPairFieldFrameSave.

Crane Extraction "loopify_pair_field_frame_save" LoopifyPairFieldFrameSave.
