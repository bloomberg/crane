(** Crane bug, under [CRANE_CHECK_IR] only: extraction fails with
      Crane IR check (frame save): a frame save the plan decides keeps a
      local the C++ reading would move
    [Loopify]; the first of two recursive calls is under an [if], and a list
    field is read both beside it and after the second call.  Without the [if]
    the check accepts.  The C++ is right without the check.
    Same message as [loopify_pair_field_frame_save], which has a pair field
    and no condition.
    Found by cranefuzz round 56 (FZ_ADT).
    Expected: extracts; [t = 2]. *)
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
