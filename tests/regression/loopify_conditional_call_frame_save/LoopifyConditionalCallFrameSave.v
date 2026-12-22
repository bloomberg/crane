(** Under [Loopify], the first of two recursive calls is under an [if], and a
    list field is read both beside it and after the second call.  The code
    after the [if] is written once per branch: where the first frame
    restored the field the second takes it by move, and where the field is
    still the argument's it is copied.
    Expected: extracts under [CRANE_CHECK_IR]; [t = 2]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Module LoopifyConditionalCallFrameSave.
Inductive d : Type := K : d | L : d -> d -> list d -> d.

Fixpoint f (t : d) (n : nat) : list d :=
  match t with
  | K => []
  | L x z y => (if Nat.even n then f z n ++ y else []) ++ f x n ++ y
  end.

Definition t : nat := List.length (f (L K K [K]) 2).
End LoopifyConditionalCallFrameSave.

Crane Extraction "loopify_conditional_call_frame_save" LoopifyConditionalCallFrameSave.
