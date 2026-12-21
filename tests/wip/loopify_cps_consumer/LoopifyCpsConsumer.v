(** Loopify decline, found extracting qedb with [Set Crane Loopify]
    after the [loopify_result_bind] fix: its compiler's
    [compile_collection] ([Backend/Collection.v]) is continuation-passing:
    a product compiles its left side with a consumer that compiles its
    right side, so self-calls sit inside the consumers it builds and
    passes down.  It declines: [loopify: cannot linearise go (a self-call
    survived the transform)], an error here under [Set Crane Loopify
    Strict].  Expected: [go] loopifies, and [m = Some 3].  Present at
    90f453d2a. *)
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
Crane Extraction "loopify_cps_consumer" LoopifyCpsConsumer.
