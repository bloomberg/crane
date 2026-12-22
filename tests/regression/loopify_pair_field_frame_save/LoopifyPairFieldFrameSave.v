(** Under [Loopify], two calls on the halves of a pair field, bound by a
    [let], then two on other fields.  A frame saved for a later call takes
    by move what an earlier one restored.
    Next to [loopify_conditional_call_frame_save].
    Expected: extracts under [CRANE_CHECK_IR]; [t = 4]. *)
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
