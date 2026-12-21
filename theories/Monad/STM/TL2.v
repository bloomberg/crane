(** The Transactional Locking II (TL2) STM algorithm (Dice, Shalev and
    Shavit, 2006): a transaction runs speculatively against a global
    version clock, logging what it reads and buffering what it writes;
    at commit it locks its write set, validates its read set, and writes
    back with a new version.  TVars live in [ST]'s store ([ST.mem]), each
    cell holding its value, version and lock bit; a TVar made in a
    transaction is put in the store at once, at version [0], since no
    other thread can see it before the transaction commits. *)
From Corelib Require Import PrimString.
From Crane Require Import Monad.ITree Monad.Error Monad.STM.TransactionDefs Monad.STM.ForkDefs.
From Crane Require Import Utils.HMap Utils.HAList Utils.Mergesort.
From Crane Require Monad.ST Monad.STM.

From Stdlib Require Import Arith.PeanoNat Bool.Bool Classes.EquivDec List.

Import ListNotations.

From ITree Require Import Basics.Basics Basics.CategoryOps Events.State Events.Exception.

Import Basics.Monads.

(** What TL2 asks of the shared store: the version clock, and the value,
    version and lock bit of each TVar, named by its location. *)
Variant tl2E (V : nat -> Type) : Type -> Type :=
| GetVersionClock : tl2E V nat
| IncVersionClock : tl2E V nat
| NewTVarTL2 (c : nat) (v : V c) : tl2E V nat
| ReadTVarTL2 (c : nat) (l : nat) : tl2E V (V c * nat * bool)
| WriteTVarTL2 (c : nat) (l : nat) (v : V c) (ver : nat) : tl2E V unit
| TryLockTVar (c : nat) (l : nat) : tl2E V bool
| UnlockTVar (c : nat) (l : nat) : tl2E V unit.

Arguments GetVersionClock {V}.
Arguments IncVersionClock {V}.
Arguments NewTVarTL2 {V} c v.
Arguments ReadTVarTL2 {V} c l.
Arguments WriteTVarTL2 {V} c l v ver.
Arguments TryLockTVar {V} c l.
Arguments UnlockTVar {V} c l.

(** What a store cell holds for TL2: the value, its version, its lock. *)
Definition tl2_cell (V : nat -> Type) (c : nat) : Type := (V c * nat * bool)%type.

(** Whether [o] is [None]. *)
Definition is_none {A} (o : option A) : bool := match o with None => true | Some _ => false end.

(** The bindings of [m], in reverse of the order they are folded in. *)
Definition to_list {V : nat -> Type} (m : ST.mem V) : list (sigT (ST.key_type V)) :=
  fold_halist (nat * nat) (ST.key_type V) (fun k v acc => existT _ k v :: acc) [] m.

Section Transactions.

  Context {V : nat -> Type}.
  Context {E : Type -> Type} `{tl2E V -< E}.

  (** Take the lock of the TVar at [l], trying until it is free. *)
  Definition spinlock_tvar (c l : nat) : itree E unit :=
    ITree.iter (fun _ => b <- trigger (TryLockTVar (V := V) c l) ;;
                         if (b : bool) then Ret (inr tt) else Ret (inl tt)) tt.

  (** The state of a speculative run: the keys read from the store and
      the write log. *)
  Definition tl2_state : Type := (list (nat * nat) * ST.mem V)%type.

  (** A TVar event of a run that started at version [rv]: reads see the
      write log first, and a read of a cell locked or newer than [rv]
      aborts the run. *)
  Definition handle_tvar_tl2 (rv : nat)
    : forall X, STM.tvarE STM.model_tvars V X -> tl2_state -> itree E (option (tl2_state * X)) :=
    fun _ e '(rs, ws) =>
      match e with
      | STM.NewTVar _ _ c v =>
          x <- trigger (NewTVarTL2 (V := V) c v) ;;
          Ret (Some ((rs, ws), x))
      | STM.ReadTVar _ _ c l =>
          match lookup (l, c) ws with
          | Some v => Ret (Some ((rs, ws), v))
          | None =>
              '(v, ver, lk) <- trigger (ReadTVarTL2 (V := V) c l) ;;
              if lk || (rv <? ver)
              then Ret None
              else Ret (Some (((l, c) :: rs, ws), v))
          end
      | STM.WriteTVar _ _ c l v =>
          Ret (Some ((rs, @add _ _ _ (ST.hmap V) (l, c) v ws), tt))
      end.

  (** After a retried [or_else] branch: its writes are undone, but its
      reads stay in the read set, since they chose the other branch. *)
  Definition rollback_tl2 (before after : tl2_state) : tl2_state :=
    (fst after, snd before).

  (** Whether a store key comes before another: by location, so that
      every transaction takes its locks in one order. *)
  Definition key_leb (x y : sigT (ST.key_type V)) : bool :=
    Nat.leb (fst (projT1 x)) (fst (projT1 y)).

  (** Implements transactions with the TL2 algorithm: run speculatively,
      then lock the write set (in key order, so no two transactions
      deadlock), take a new version, validate the read set, and write
      back, or release the locks and abort. *)
  Definition tl2 : transactionE (STM.stmE STM.model_tvars V) ~> itree E :=
    fun _ e =>
      match e with
      | Transaction t0 =>
          rv <- trigger (GetVersionClock (V := V)) ;;
          '((rs, ws), o) <- STM.run_transaction (handle_tvar_tl2 rv) rollback_tl2 t0
                              ([], @HMap.empty _ _ _ (ST.hmap V)) ;;
          match o with
          | STM.Done a =>
              let locks := Mergesort.sort key_leb (to_list ws) in
              fold_left (fun (acc : itree E unit) '(existT _ (l, c) _) =>
                           acc ;; spinlock_tvar c l)
                        locks (Ret tt) ;;
              wv <- trigger (IncVersionClock (V := V)) ;;
              validated <- fold_right (fun '(l, c) (t : itree E bool) =>
                                  '(_, ver, lk) <- trigger (ReadTVarTL2 (V := V) c l) ;;
                                  if (lk && is_none (lookup (l, c) ws)) || (rv <? ver)
                                  then Ret false
                                  else t)
                                (Ret true) rs ;;
              if negb validated
              then
                fold_left (fun (acc : itree E unit) '(existT _ (l, c) _) =>
                             acc ;; trigger (UnlockTVar (V := V) c l))
                          locks (Ret tt) ;;
                Ret None
              else
                fold_left (fun (acc : itree E unit) '(existT _ (l, c) v) =>
                             acc ;; trigger (WriteTVarTL2 (V := V) c l v wv))
                          locks (Ret tt) ;;
                Ret (Some a)
          | _ => Ret None
          end
      end.

End Transactions.

Section Store.

  Context {V : nat -> Type}.
  Context {E : Type -> Type} `{exceptE Err -< E}.

  (** The cell at location [l] and code [c], or a failure. *)
  Definition tl2_cell_of (c l : nat) (m : ST.mem (tl2_cell V)) : itree E (tl2_cell V c) :=
    match lookup (l, c) m with
    | Some x => Ret x
    | None => failwith "TL2: no such TVar"
    end.

  (** The shared store of TL2: the version clock and a cell per TVar. *)
  Definition handle_tl2 : tl2E V ~> stateT (nat * ST.mem (tl2_cell V)) (itree E) :=
    fun _ e '(vc, m) =>
      match e with
      | GetVersionClock => Ret (vc, m, vc)
      | IncVersionClock => Ret (S vc, m, S vc)
      | NewTVarTL2 c v =>
          let l := ST.fresh m in
          Ret (vc, add (l, c) ((v, 0, false) : tl2_cell V c) m, l)
      | ReadTVarTL2 c l => x <- tl2_cell_of c l m ;; Ret (vc, m, x)
      | WriteTVarTL2 c l v wv =>
          Ret (vc, add (l, c) ((v, wv, false) : tl2_cell V c) m, tt)
      | TryLockTVar c l =>
          '(v, wv, lk) <- tl2_cell_of c l m ;;
          if (lk : bool)
          then Ret (vc, m, false)
          else Ret (vc, add (l, c) ((v, wv, true) : tl2_cell V c) m, true)
      | UnlockTVar c l =>
          '(v, wv, _) <- tl2_cell_of c l m ;;
          Ret (vc, add (l, c) ((v, wv, false) : tl2_cell V c) m, tt)
      end.

End Store.

(** Run a forking program of transactions with TL2, round-robin, each
    event of a transaction a step of its own; returns the version clock
    and the final store. *)
Definition run_tl2 {V : nat -> Type}
  (t1 : itree (transactionE (STM.stmE STM.model_tvars V) +' forkE) unit)
  : itree (exceptE Err) (nat * ST.mem (tl2_cell V) * unit) :=
  let t2 : itree (forkE +' tl2E V) unit := interp (case_ tl2 handle_trigger) t1 in
  let t3 : itree (tl2E V) unit := schedule_rr [t2] in
  let t4 : stateT _ (itree (exceptE Err)) _ :=
    interp_state (fun _ e => handle_tl2 _ e) t3 in
  t4 (0, @HMap.empty _ _ _ (ST.hmap (tl2_cell V))).
