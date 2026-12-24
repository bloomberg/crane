(** Loopify's limit on continuation-passing recursion (the shape of qedb's
    [compile_collection], [Backend/Collection.v]): [go] calls itself inside
    the consumers it builds and passes down, so the call runs whenever a
    consumer is invoked, not where [go] could push a frame.  Loopify does
    not cover such calls (docs/Reference-Manual.md, [Set Crane Loopify]):
    under [Set Crane Loopify Strict] the extraction is an error, and without
    [Strict] [go] stays recursive and computes [m = Some 3]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module LoopifyCpsConsumer.

Inductive query := Leaf : nat -> query | Prod : query -> query -> query | Even : query -> query.

Definition consumer := nat -> nat -> option nat.

Fixpoint go (q : query) (k : consumer) (b : nat) : option nat :=
  match q with
  | Leaf n => k n b
  | Prod q1 q2 => go q1 (fun a b1 => go q2 (fun c b2 => k (a + c) b2) b1) b
  | Even q1 => go q1 (fun a b1 => if Nat.even a then k a b1 else Some b1) b
  end.

Definition m : option nat := go (Prod (Leaf 1) (Even (Leaf 2))) (fun a b => Some (a + b)) 0.

End LoopifyCpsConsumer.

Set Crane Loopify.
Set Crane Loopify Strict.
Fail Crane Extraction "loopify_cps_consumer_strict" LoopifyCpsConsumer.
Unset Crane Loopify Strict.
Crane Extraction "loopify_cps_consumer" LoopifyCpsConsumer.
