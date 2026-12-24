(** A local fixpoint returning a [nat] inside a branch of a
    [unit]-returning ST function, reading the reference on each step.
    With the reference at 1, [v2 p 2] writes [(5 * 2) mod 97 = 10].
    Ephyra round 33. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From ITree Require Import ITree.
From Crane Require Import Monad.ITree.
From Crane Require Monad.ST.
Import Monads.
Local Open Scope monad_scope.
Module StLocalFixReturn.
Definition v2 {R : ST.Refs} (p : ST.ref nat) (i : nat) : itree (ST.stE R (fun _ => nat)) unit :=
  (if Nat.ltb i 5 then (
      let fix h3 (k4 : nat) (acc5 : nat) : itree (ST.stE R (fun _ => nat)) nat :=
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
