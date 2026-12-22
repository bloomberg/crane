(** Crane bug: compile error, "no viable conversion from
    'shared_ptr<List<d>>' to 'crane::shared_box<List<d>>'".  Under [Loopify]
    and [SharedVariant], [f] rebuilds a cell front to back; the [list d] field
    [a] is kept in the new cell and read by a closure in it.  The cell boxes
    the field with [std::make_shared] where [SharedVariant] stores a
    [crane::shared_box]:
      std::make_shared<std::decay_t<decltype(a_value)>>(a_value)
    With the closure alone, with [list nat] in place of [list d], or without
    [SharedVariant], it compiles.
    Found by cranefuzz round 55 (FZ_ADT).
    Expected: compiles; [t = 15]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Set Crane SharedVariant.
Module LoopifySharedFieldKeptAndCaptured.
Inductive d : Type := K0 : d | K3 : list d -> d -> (nat -> nat) -> d.

Fixpoint f (t : d) : d :=
  match t with
  | K0 => K0
  | K3 a b _ => K3 a (f b) (fun n => n + List.length a)
  end.

Definition t : nat :=
  match f (K3 [K0] K0 S) with
  | K3 a _ c => List.length a * 10 + c 4
  | K0 => 5
  end.
End LoopifySharedFieldKeptAndCaptured.

Crane Extraction "loopify_shared_field_kept_and_captured" LoopifySharedFieldKeptAndCaptured.
