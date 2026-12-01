(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [STHashTable] in the store of a whole program: every operation on
    tables from [nat] to [nat], including growth past the initial size,
    delete then reinsert, and [alter], in a store that holds a [nat]
    counter beside the tables.  The programs are checked in the model
    ([ST.run_global_dependent]) and in C++ ([ST.run_global_cpp]). *)

From Stdlib Require Import Arith.PeanoNat List.

From ITree Require Import
  Events.Exception
  ITree
.

From Crane Require Monads.ST Monads.STHashTable.
From Crane Require Import
  Extraction
  Mapping.NatInt
  Monads.Error
  Monads.HashTableDefs
  Monads.ITree
.

Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

(** The value types of the program's store: code [0] holds buckets, code
    [1] table states, every other code [nat]s.  The states mention the
    arrays, so the store depends on the [Refs]. *)
Definition store (R : ST.Refs) (c : nat) : Type :=
  match c with
  | O => bucket nat nat
  | 1 => STHashTable.state R nat nat
  | _ => nat
  end.

(** Buckets are stored at code [0]. *)
#[global] Instance code_bucket (R : ST.Refs) : ST.Code (store R) (bucket nat nat) :=
  {| ST.code := 0; ST.code_ok := eq_refl |}.

(** Table states are stored at code [1]. *)
#[global] Instance code_state (R : ST.Refs) : ST.Code (store R) (STHashTable.state R nat nat) :=
  {| ST.code := 1; ST.code_ok := eq_refl |}.

(** Counters are stored at code [2]. *)
#[global] Instance code_nat (R : ST.Refs) : ST.Code (store R) nat :=
  {| ST.code := 2; ST.code_ok := eq_refl |}.

(** Codes have no C++ ([ST.Code] is skipped), so neither do these. *)
Crane Extract Skip code_bucket.
Crane Extract Skip code_state.
Crane Extract Skip code_nat.

Section Programs.

  (** The programs are polymorphic in [R], as [ST.run_global_dependent]
      requires. *)
  Context {R : ST.Refs}.

  (** The store of tables and counters, and failure. *)
  Notation E0 := (ST.Event R (store R) +' exceptE Err).

  (** A table from [nat] to [nat]. *)
  Notation table := (STHashTable.t R nat nat).

  (** Binds [k] to [k * k] for every [k] of [ks]. *)
  Definition insert_squares (tbl : table) (ks : list nat) : itree E0 unit :=
    ST.for_each_with ks tt (fun _ k => STHashTable.insert tbl k (k * k)).

  (** [n] squares in a table of two buckets, which grows past them: the
      size, two lookups and the entries. *)
  Definition growth (n : nat)
    : itree E0 (nat * option nat * option nat * list (nat * nat)) :=
    tbl <- STHashTable.new_sized 2;;
    insert_squares tbl (seq 0 n);;
    s <- STHashTable.size tbl;;
    a <- STHashTable.lookup tbl 7;;
    b <- STHashTable.lookup tbl n;;
    kvs <- STHashTable.to_list tbl;;
    Ret (s, a, b, kvs).

  (** Delete [2], delete it again, then reinsert it: the lookups and sizes
      after each step. *)
  Definition delete_reinsert
    : itree E0 (option nat * nat * nat * option nat * nat) :=
    tbl <- STHashTable.new;;
    insert_squares tbl [1; 2; 3];;
    STHashTable.delete tbl 2;;
    gone <- STHashTable.lookup tbl 2;;
    s1 <- STHashTable.size tbl;;
    STHashTable.delete tbl 2;;
    s2 <- STHashTable.size tbl;;
    STHashTable.insert tbl 2 100;;
    back <- STHashTable.lookup tbl 2;;
    s3 <- STHashTable.size tbl;;
    Ret (gone, s1, s2, back, s3).

  (** Counts one more occurrence of [k]. *)
  Definition bump (tbl : table) (k : nat) : itree E0 unit :=
    STHashTable.alter tbl k (fun o =>
      match o with
      | Some c => Some (S c)
      | None => Some 1
      end).

  (** The occurrences of each element of [xs], counted by [alter]; then
      [alter] unbinds [0]. *)
  Definition counts (xs : list nat) : itree E0 (nat * list (nat * nat)) :=
    tbl <- STHashTable.new_sized 1;;
    ST.for_each_with xs tt (fun _ x => bump tbl x);;
    STHashTable.alter tbl 0 (fun _ => None);;
    s <- STHashTable.size tbl;;
    kvs <- STHashTable.to_list tbl;;
    Ret (s, kvs).

  (** [of_list] (a later binding wins), the sum of the values by [fold],
      and a copy with every value doubled by [iter]. *)
  Definition fold_iter (kvs : list (nat * nat))
    : itree E0 (nat * nat * list (nat * nat)) :=
    tbl <- STHashTable.of_list kvs;;
    s <- STHashTable.size tbl;;
    total <- STHashTable.fold (fun acc _ v => Ret (acc + v)) 0 tbl;;
    copy <- STHashTable.new;;
    STHashTable.iter (fun k v => STHashTable.insert copy k (2 * v)) tbl;;
    kvs' <- STHashTable.to_list copy;;
    Ret (s, total, kvs').

  (** A table and a counter share the store: the occurrences of [xs]
      counted in the table, the new keys in the counter. *)
  Definition distinct_and_size (xs : list nat) : itree E0 (nat * nat) :=
    tbl <- STHashTable.new_sized 1;;
    fresh <- ST.new_ref 0;;
    ST.for_each_with xs tt (fun _ x =>
      o <- STHashTable.lookup tbl x;;
      match o with
      | Some _ => Ret tt
      | None => n <- ST.read_ref fresh;; ST.write_ref fresh (S n)
      end;;
      bump tbl x);;
    d <- ST.read_ref fresh;;
    s <- STHashTable.size tbl;;
    Ret (d, s).

End Programs.

(** Sorts entries by key, so that the model's results compare. *)
Definition sort_entries (kvs : list (nat * nat)) : list (nat * nat) :=
  fold_right (fun kv acc =>
    filter (fun e => Nat.ltb (fst e) (fst kv)) acc ++ kv
      :: filter (fun e => Nat.leb (fst kv) (fst e)) acc) [] kvs.

(** In the model: [growth 20] keeps every square through three doublings. *)
Example growth_model :
  burn 5000 (ITree.map (fun '(s, a, b, kvs) => (s, a, b, sort_entries kvs))
    (ST.run_global_dependent (fun R => growth (R := R) 20)))
  = Ret (20, Some 49, None, map (fun k => (k, k * k)) (seq 0 20)).
Proof. vm_compute. reflexivity. Qed.

(** In the model: [delete_reinsert]. *)
Example delete_reinsert_model :
  burn 5000 (ST.run_global_dependent (fun R => delete_reinsert (R := R)))
  = Ret (None, 2, 2, Some 100, 3).
Proof. vm_compute. reflexivity. Qed.

(** In the model: [counts]. *)
Example counts_model :
  burn 5000 (ITree.map (fun '(s, kvs) => (s, sort_entries kvs))
    (ST.run_global_dependent (fun R => counts (R := R) [3; 0; 1; 3; 0; 3])))
  = Ret (2, [(1, 1); (3, 3)]).
Proof. vm_compute. reflexivity. Qed.

(** In the model: [distinct_and_size]. *)
Example distinct_and_size_model :
  burn 5000 (ST.run_global_dependent (fun R => distinct_and_size (R := R) [3; 0; 1; 3; 0; 3]))
  = Ret (3, 3).
Proof. vm_compute. reflexivity. Qed.

Module GlobalHashTableTest.
  (** [growth], its store run in place. *)
  Definition growth (n : nat) := ST.run_global_cpp (growth (R := ST.cpp_refs) n).
  (** [delete_reinsert], its store run in place. *)
  Definition delete_reinsert := ST.run_global_cpp (delete_reinsert (R := ST.cpp_refs)).
  (** [counts], its store run in place. *)
  Definition counts (xs : list nat) := ST.run_global_cpp (counts (R := ST.cpp_refs) xs).
  (** [fold_iter], its store run in place. *)
  Definition fold_iter (kvs : list (nat * nat)) :=
    ST.run_global_cpp (fold_iter (R := ST.cpp_refs) kvs).
  (** [distinct_and_size], its store run in place. *)
  Definition distinct_and_size (xs : list nat) :=
    ST.run_global_cpp (distinct_and_size (R := ST.cpp_refs) xs).
End GlobalHashTableTest.

Crane Extraction "global_hash_table_test" GlobalHashTableTest.
