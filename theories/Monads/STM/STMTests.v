(** Computed tests of the STM models: Justine Frank's examples (Fibonacci,
    TVar reads and writes, MVars by [retry]), serializability (threads
    with conflicting transactions end as some sequential order would),
    and [or_else]; each checked with [vm_compute] for every model, and for
    the reference model [STM.run] where it applies. *)
From Crane.Monads Require Import ITree Error Indices Store.
From Crane.Monads.STM Require Import
     ForkDefs
     TransactionDefs
     AtomicTransactions
     SGL
     TL2.
From Crane.Utils Require Import HMap HAList.
From Crane Require Monads.STM.

From Stdlib Require Import Arith.PeanoNat List Classes.EquivDec.
Import ListNotations.

From ITree Require Import ITree Basics.Basics Events.Exception.
Import ITreeNotations.

Section example.

  (** Every TVar holds a [nat]. *)
  Notation nats := (fun _ : nat => nat).

  (** Programs: transactions in threads. *)
  Notation prog V := (itree (STM.runStmE nat V +' forkE) unit).

  (** One Fibonacci step on the pair [(x0, x1)]. *)
  Definition fib_trans (x0 x1 : STM.tvar (nats 0)) : itree (STM.stmE nat nats) unit :=
    v0 <- STM.read_tvar x0 ;;
    v1 <- STM.read_tvar x1 ;;
    STM.write_tvar x0 v1 ;;
    STM.write_tvar x1 (v0 + v1).

  (** [n] threads, each one Fibonacci step from [(0, 1)]. *)
  Definition fib (n : nat) : prog nats :=
    '(x, y) <- STM.atomically (
      x <- STM.new_tvar 0 0 ;;
      y <- STM.new_tvar 0 1 ;;
      Ret (x, y)) ;;
    (fix fib_ n :=
      match n with
      | 0 => Ret tt
      | S n => fork (STM.atomically (fib_trans x y)) (fib_ n)
      end) n.

  (** The result of [t] after [n] steps, if it has finished. *)
  Definition force {E A} (n : nat) (t : itree E A) : option A :=
    match observe (burn n t) with
    | RetF a => Some a
    | _ => None
    end.

  (** The values at the given locations (all at index [0]) of a store
      whose cells hold [C], read through [get]. *)
  Definition values_at {V : nat -> Type} {C : nat -> Type} (get : forall i, C i -> V i)
    (locs : list nat) (m : halist (@idx_key nat nat) (idx_key_type C)) : list (option (V 0)) :=
    map (fun l => option_map (get 0) (read_cell l 0 m)) locs.

  (** The final values at [locs] under each model, [None] if the model did
      not finish in [fuel] steps; [V] must be [nats] here. *)
  Definition by_atomic (fuel : nat) (locs : list nat) (p : prog nats) : option (list (option nat)) :=
    option_map (fun '(m, _) => values_at (V := nats) (fun _ v => v) locs m)
               (force fuel (run_atomic_transactions (run_atomically p))).
  Definition by_lock (fuel : nat) (locs : list nat) (p : prog nats) : option (list (option nat)) :=
    option_map (fun '(m, _) => values_at (V := nats) (fun _ v => v) locs m)
               (force fuel (run_single_lock (run_atomically p))).
  Definition by_tl2 (fuel : nat) (locs : list nat) (p : prog nats) : option (list (option nat)) :=
    option_map (fun '(_, m, _) => values_at (V := nats) (fun _ c => fst (fst c)) locs m)
               (force fuel (run_tl2 (run_atomically p))).

  (** Whether the values read are exactly [e]. *)
  Fixpoint same (vs : list (option nat)) (e : list nat) : bool :=
    match vs, e with
    | [], [] => true
    | Some v :: vs', x :: e' => Nat.eqb v x && same vs' e'
    | _, _ => false
    end.

  (** Whether a model's answer is one of [expected]. *)
  Definition one_of (r : option (list (option nat))) (expected : list (list nat)) : bool :=
    match r with
    | Some vs => existsb (same vs) expected
    | None => false
    end.

  Example fib_atomic : one_of (by_atomic 300 [1; 2] (fib 8)) [[21; 34]] = true.
  Proof. vm_compute. reflexivity. Qed.
  Example fib_lock : one_of (by_lock 1000 [1; 2] (fib 8)) [[21; 34]] = true.
  Proof. vm_compute. reflexivity. Qed.
  Example fib_tl2 : one_of (by_tl2 3000 [1; 2] (fib 8)) [[21; 34]] = true.
  Proof. vm_compute. reflexivity. Qed.

  (** A TVar made, read and written in separate transactions. *)
  Definition read_test : prog nats :=
    x <- STM.atomically (STM.new_tvar 0 21) ;;
    STM.atomically (STM.read_tvar x) ;;
    Ret tt.

  Definition write_test : prog nats :=
    x <- STM.atomically (STM.new_tvar 0 22) ;;
    STM.atomically (STM.write_tvar x 23).

  Definition inc_test : prog nats :=
    x <- STM.new_tvar_io 0 0 ;;
    STM.atomically (STM.modify_tvar x S).

  Example read_tl2 : one_of (by_tl2 1000 [1] read_test) [[21]] = true.
  Proof. vm_compute. reflexivity. Qed.
  Example write_tl2 : one_of (by_tl2 1000 [1] write_test) [[23]] = true.
  Proof. vm_compute. reflexivity. Qed.
  Example inc_tl2 : one_of (by_tl2 1000 [1] inc_test) [[1]] = true.
  Proof. vm_compute. reflexivity. Qed.

  (** An MVar is a TVar holding [Some] value or [None]: taking from an
      empty one, or putting into a full one, retries. *)

  (** Index [0] holds numbers, every other index an optional number. *)
  Notation D := (fun i : nat => match i return Type with 0 => nat | S _ => option nat end).

  (** Take the value out of the MVar [t], retrying while it is empty. *)
  Definition take (t : STM.tvar (D 1)) : itree (STM.stmE nat D) nat :=
    v <- STM.read_tvar t ;;
    match v with
    | None => STM.retry
    | Some a => STM.write_tvar t None ;; Ret a
    end.

  (** Put [a] into the MVar [t], retrying while it is full. *)
  Definition put (t : STM.tvar (D 1)) (a : nat) : itree (STM.stmE nat D) unit :=
    v <- STM.read_tvar t ;;
    match v with
    | None => STM.write_tvar t (Some a)
    | Some _ => STM.retry
    end.

  (** Two threads pass [3] and [4] through an MVar; the second waits for
      their sum, [7], and stores it in [done]. *)
  Definition message_passing : prog D :=
    mv <- STM.atomically (STM.new_tvar 1 None) ;;
    done <- STM.atomically (STM.new_tvar 0 0) ;;
    fork (v1 <- STM.atomically (take mv) ;; v2 <- STM.atomically (take mv) ;;
          STM.atomically (put mv (v1 + v2)))
         (STM.atomically (put mv 3) ;; STM.atomically (put mv 4) ;;
          STM.atomically (r <- take mv ;; STM.write_tvar done r)).

  (** The value of [done] (location [2], index [0]) at the end. *)
  Definition done_of {C : nat -> Type} (get : C 0 -> nat)
    (m : halist (@idx_key nat nat) (idx_key_type C)) : option nat :=
    option_map get (read_cell 2 0 m).

  Example message_passing_atomic :
    option_map (fun '(m, _) => done_of (C := D) (fun v => v) m)
      (force 300 (run_atomic_transactions (run_atomically message_passing))) = Some (Some 7).
  Proof. vm_compute. reflexivity. Qed.
  Example message_passing_lock :
    option_map (fun '(m, _) => done_of (C := D) (fun v => v) m)
      (force 600 (run_single_lock (run_atomically message_passing))) = Some (Some 7).
  Proof. vm_compute. reflexivity. Qed.
  Example message_passing_tl2 :
    option_map (fun '(_, m, _) => done_of (C := tl2_cell D) (fun c => fst (fst c)) m)
      (force 3000 (run_tl2 (run_atomically message_passing))) = Some (Some 7).
  Proof. vm_compute. reflexivity. Qed.

  (** Serializability: [x] starts at [1]; one thread doubles it, another
      adds [3], a third adds [1] in two writes of one transaction.  The six
      sequential orders give [6], [7], [9] or [10]; a lost update would
      give [2], [4] or [5]. *)
  Definition non_commuting : prog nats :=
    x <- STM.new_tvar_io 0 1 ;;
    fork (STM.atomically (STM.modify_tvar x (fun v => v * 2)))
         (fork (STM.atomically (STM.modify_tvar x (fun v => v + 3)))
               (STM.atomically (v <- STM.read_tvar x ;; STM.write_tvar x 0 ;;
                                STM.write_tvar x (v + 1)))).

  (** The final [x] of the sequential orders of the three threads. *)
  Definition non_commuting_orders : list (list nat) := [[6]; [7]; [9]; [10]].

  Example non_commuting_atomic : one_of (by_atomic 500 [1] non_commuting) non_commuting_orders = true.
  Proof. vm_compute. reflexivity. Qed.
  Example non_commuting_lock : one_of (by_lock 1500 [1] non_commuting) non_commuting_orders = true.
  Proof. vm_compute. reflexivity. Qed.
  Example non_commuting_tl2 : one_of (by_tl2 3000 [1] non_commuting) non_commuting_orders = true.
  Proof. vm_compute. reflexivity. Qed.

  (** Serializability: one thread moves [3] from [a] to [b] in two writes;
      another copies [a + b] into [c].  Any sequential order sees the sum
      [10], never the state between the two writes. *)
  Definition transfer : prog nats :=
    a <- STM.new_tvar_io 0 10 ;;
    b <- STM.new_tvar_io 0 0 ;;
    c <- STM.new_tvar_io 0 0 ;;
    fork (STM.atomically (va <- STM.read_tvar a ;; STM.write_tvar a (va - 3) ;;
                          vb <- STM.read_tvar b ;; STM.write_tvar b (vb + 3)))
         (STM.atomically (va <- STM.read_tvar a ;; vb <- STM.read_tvar b ;;
                          STM.write_tvar c (va + vb))).

  Example transfer_atomic : one_of (by_atomic 500 [1; 2; 3] transfer) [[7; 3; 10]] = true.
  Proof. vm_compute. reflexivity. Qed.
  Example transfer_lock : one_of (by_lock 1500 [1; 2; 3] transfer) [[7; 3; 10]] = true.
  Proof. vm_compute. reflexivity. Qed.
  Example transfer_tl2 : one_of (by_tl2 3000 [1; 2; 3] transfer) [[7; 3; 10]] = true.
  Proof. vm_compute. reflexivity. Qed.

  (** [or_else]: take from the queue [q] (a number, [0] for empty) or
      else record [100]; another thread fills [q] with [5].  Sequentially
      the taker runs first ([r = 100], [q = 5]) or second ([r = 5],
      [q = 0]); the writes of a retried first branch are undone. *)
  Definition or_else_race : prog nats :=
    q <- STM.new_tvar_io 0 0 ;;
    r <- STM.new_tvar_io 0 0 ;;
    fork (STM.atomically (v <- STM.or_else (v <- STM.read_tvar q ;; STM.write_tvar r 1 ;;
                                            STM.check (0 <? v) ;; STM.write_tvar q 0 ;; Ret v)
                                           (Ret 100) ;;
                          STM.write_tvar r v))
         (STM.atomically (STM.write_tvar q 5)).

  Definition or_else_orders : list (list nat) := [[5; 100]; [0; 5]].

  Example or_else_atomic : one_of (by_atomic 500 [1; 2] or_else_race) or_else_orders = true.
  Proof. vm_compute. reflexivity. Qed.
  Example or_else_lock : one_of (by_lock 1500 [1; 2] or_else_race) or_else_orders = true.
  Proof. vm_compute. reflexivity. Qed.
  Example or_else_tl2 : one_of (by_tl2 3000 [1; 2] or_else_race) or_else_orders = true.
  Proof. vm_compute. reflexivity. Qed.

  (** Nested [or_else]: the first two branches retry, their writes undone,
      and the third answers. *)
  Definition or_else_nested : itree (STM.runStmE nat nats +' exceptE Err) nat :=
    x <- STM.new_tvar_io 0 1 ;;
    STM.atomically (STM.or_else (STM.write_tvar x 2 ;; STM.retry)
                      (STM.or_else (STM.write_tvar x 3 ;; STM.retry)
                                   (v <- STM.read_tvar x ;; STM.write_tvar x (v + 10) ;; Ret v))) ;;
    STM.atomically (STM.read_tvar x).

  Example or_else_nested_run :
    option_map snd (force 100 (STM.run or_else_nested)) = Some 11.
  Proof. vm_compute. reflexivity. Qed.

  Example or_else_nested_tl2 :
    one_of (by_tl2 1000 [1]
              (x <- STM.new_tvar_io 0 1 ;;
               STM.atomically (STM.or_else (STM.write_tvar x 2 ;; STM.retry)
                                 (STM.or_else (STM.write_tvar x 3 ;; STM.retry)
                                              (v <- STM.read_tvar x ;; STM.write_tvar x (v + 10)))))) [[11]] = true.
  Proof. vm_compute. reflexivity. Qed.

  (** The reference model: a retry with no other thread fails. *)
  Example retry_alone_run :
    match force 100 (STM.run (V := nats) (STM.atomically (E := STM.runStmE nat nats +' exceptE Err)
                                                         (STM.retry (A := unit)))) with
    | None => true
    | Some _ => false
    end = true.
  Proof. vm_compute. reflexivity. Qed.

End example.
