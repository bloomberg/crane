(** Crane bug (Ephyra round 33, pre-existing): a local fixpoint returning a
    [nat] inside a branch of a [unit]-returning ST function.  Expected: the
    lambda returns the fixpoint's value, [(acc5 * i) mod 97] after reading
    the reference on each step.  Actual: its loop writes [return;] in a
    lambda declared to return [uint64_t] (clang: non-void block should
    return a value), and the reads are dropped. *)
From Crane Require Import Mapping.NatInt.
From Crane Require Extraction.
From ITree Require Import ITree.
From Crane Require Import Monads.ITree.
From Crane Require Monads.ST.
Import Monads.
Local Open Scope monad_scope.
Module StLocalFixReturn.
Definition v2 {R : ST.Refs} (p : ST.ref nat) (i : nat) : itree (ST.Event R (fun _ => nat)) unit :=
  (if Nat.ltb i 5 then (
      let fix h3 (k4 : nat) (acc5 : nat) : itree (ST.Event R (fun _ => nat)) nat :=
        match k4 with
        | O => Ret (Nat.modulo (acc5 * i) 97)
        | S km8 => x9 <- ST.read_ref p;; h3 km8 (x9 + acc5)
        end in
      y12 <- h3 3 i;;
      ST.write_ref p y12;;
      Ret tt) else Ret tt);;
  Ret tt.
End StLocalFixReturn.
Crane Extraction "st_local_fix_return" StLocalFixReturn.
