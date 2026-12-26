From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

(* A tail call inside the continuations of nested result binds is a step of
   the loop, as it is through the matches the binds stand for: a long input
   must not grow the stack. *)
Module ResultBindTail.

Inductive result (A : Type) :=
| Ok : A -> result A
| Err : nat -> result A.
Arguments Ok {A}.
Arguments Err {A}.

Definition bind {A B} (r : result A) (f : A -> result B) : result B :=
  match r with Ok a => f a | Err e => Err e end.

Definition row_of (n : nat) : result (nat * nat) :=
  match n with 0 => Err 0 | S k => Ok (n, k) end.

Definition checked (n : nat) : result nat :=
  match n with 0 => Err 1 | S k => Ok k end.

Fixpoint rows_bind (rows : list nat) (as_ bs : list nat) : result (list nat * list nat) :=
  match rows with
  | [] => Ok (rev_append as_ [], rev_append bs [])
  | n :: rest => bind (row_of n) (fun '(a, b) =>
      bind (checked a) (fun c => rows_bind rest (c :: as_) (b :: bs)))
  end.

(* Four deep, each reading what the ones around it bound. *)
Fixpoint sum_bind (rows : list nat) (acc : nat) : result nat :=
  match rows with
  | [] => Ok acc
  | n :: rest =>
      bind (row_of n) (fun '(a, b) =>
      bind (checked a) (fun c =>
      bind (checked (S b)) (fun d =>
      bind (checked (S (c - d))) (fun e => sum_bind rest (acc + e + a - b)))))
  end.

Definition firsts (r : result (list nat * list nat)) : nat :=
  match r with Ok (a, b) => length a + length b | Err e => e end.
Definition value (r : result nat) : nat := match r with Ok n => n | Err e => 100 + e end.

Definition rows_run (n x : nat) : nat := firsts (rows_bind (repeat 3 n ++ [x]) [] []).
Definition sum_run (n x : nat) : nat := value (sum_bind (repeat 3 n ++ [x]) 0).

Example rows_ok : rows_run 4 2 = 10. Proof. reflexivity. Qed.
Example rows_err : rows_run 4 0 = 0. Proof. reflexivity. Qed.
Example sum_ok : sum_run 4 2 = 5. Proof. reflexivity. Qed.
Example sum_err : sum_run 4 0 = 100. Proof. reflexivity. Qed.

End ResultBindTail.

Set Crane Loopify.
Crane Extraction "result_bind_tail" ResultBindTail.
