(** The Transactional Locking II (TL2) STM algorithm (Dice, Shalev and
    Shavit, 2006): a transaction runs speculatively against a global
    version clock, logging what it reads and buffering what it writes;
    at commit it locks its write set, validates its read set, and writes
    back with a new version.  TVars live in the shared store
    ([Monads.Store]), each cell holding its value, version and lock bit; a
    TVar made in a transaction is put in the store at once, at version
    [0], since no other thread can see it before the transaction
    commits. *)
From Corelib Require Import PrimString.
From Crane.Monads Require Import ITree Error Indices Store STM.TransactionDefs STM.ForkDefs.
From Crane.Utils Require Import HMap HAList Mergesort.
From Crane Require Monads.STM.

From Stdlib Require Import Arith.PeanoNat Bool.Bool Classes.EquivDec List.

Import ListNotations.

From ExtLib Require Import CmpDec Data.List Structures.Reducible.

From ITree Require Import Basics.Basics Basics.CategoryOps Events.State Events.Exception.

Import Basics.Monads.

Section Events.

  Variable (T : Type).
  Context `{STM.TVarClass T}.

  (** What TL2 asks of the shared store: the version clock, and the
      value, version and lock bit of each TVar. *)
  Variant tl2E (V : T -> Type) : Type -> Type :=
  | GetVersionClock : tl2E V nat
  | IncVersionClock : tl2E V nat
  | NewTVarTL2 (idx : T) (v : V idx) : tl2E V (STM.tvar (V idx))
  | ReadTVarTL2 (idx : T) : STM.tvar (V idx) -> tl2E V (V idx * nat * bool)
  | WriteTVarTL2 (idx : T) : STM.tvar (V idx) -> V idx -> nat -> tl2E V unit
  | TryLockTVar (idx : T) : STM.tvar (V idx) -> tl2E V bool
  | UnlockTVar (idx : T) : STM.tvar (V idx) -> tl2E V unit.

End Events.

Arguments GetVersionClock {T _ V}.
Arguments IncVersionClock {T _ V}.
Arguments NewTVarTL2 {T _ V} idx v.
Arguments ReadTVarTL2 {T _ V} idx _.
Arguments WriteTVarTL2 {T _ V} idx _ _ _.
Arguments TryLockTVar {T _ V} idx _.
Arguments UnlockTVar {T _ V} idx _.

(** What a store cell holds for TL2: the value, its version, its lock. *)
Definition tl2_cell {T} (V : T -> Type) (idx : T) : Type := (V idx * nat * bool)%type.

(** Whether [o] is [None]. *)
Definition is_none {A} (o : option A) : bool := match o with None => true | Some _ => false end.

(** The elements of [m], in the order [fold] visits them. *)
Definition to_list {M A} `{Foldable M A} : M -> list A := fold cons [].

Section Transactions.

  Context {T : Type} (ltu : T -> T -> Prop) `{Ix_Correct T ltu} `{STM.TVarClass T}.
  Context {V : T -> Type}.
  Context {M : Type} `{HMap (@idx_key T T) (idx_key_type V) M}.
  Context `{Foldable M (sigT (@idx_key_type T T V))}.
  Context {E : Type -> Type} `{tl2E T V -< E}.

  (** Take the lock of [x], trying until it is free. *)
  Definition spinlock_tvar {idx : T} (x : STM.tvar (V idx)) : itree E unit :=
    ITree.iter (fun _ => b <- trigger (TryLockTVar idx x) ;;
                         if (b : bool) then Ret (inr tt) else Ret (inl tt)) tt.

  (** The state of a speculative run: the keys read from the store and
      the write log. *)
  Definition tl2_state : Type := (list (T * T) * M)%type.

  (** A TVar event of a run that started at version [rv]: reads see the
      write log first, and a read of a cell locked or newer than [rv]
      aborts the run. *)
  Definition handle_tvar_tl2 (rv : nat)
    : forall X, STM.Event T V X -> tl2_state -> itree E (option (tl2_state * X)) :=
    fun _ e '(rs, ws) =>
      match e with
      | STM.NewTVar _ _ idx v =>
          x <- trigger (NewTVarTL2 idx v) ;;
          Ret (Some ((rs, ws), x))
      | STM.ReadTVar _ _ idx x =>
          let loc := STM.tvar_index (V idx) x in
          match read_cell loc idx ws with
          | Some v => Ret (Some ((rs, ws), v))
          | None =>
              '(v, ver, l) <- trigger (ReadTVarTL2 idx x) ;;
              if l || (rv <? ver)
              then Ret None
              else Ret (Some (((loc, idx) :: rs, ws), v))
          end
      | STM.WriteTVar _ _ idx x v =>
          Ret (Some ((rs, write_cell (STM.tvar_index (V idx) x) idx v ws), tt))
      end.

  (** After a retried [or_else] branch: its writes are undone, but its
      reads stay in the read set, since they chose the other branch. *)
  Definition rollback_tl2 (before after : tl2_state) : tl2_state :=
    (fst after, snd before).

  (** Whether a store key comes before another: by location, so that
      every transaction takes its locks in one order. *)
  Definition key_leb (x y : sigT (@idx_key_type T T V)) : bool :=
    match cmp_dec (fst (projT1 x)) (fst (projT1 y)) with
    | Gt => false
    | _ => true
    end.

  (** Implements transactions with the TL2 algorithm: run speculatively,
      then lock the write set (in key order, so no two transactions
      deadlock), take a new version, validate the read set, and write
      back, or release the locks and abort. *)
  Definition tl2 : transactionE (STM.stmE T V) ~> itree E :=
    fun _ e =>
      match e with
      | Transaction t0 =>
          rv <- trigger (GetVersionClock (T := T) (V := V)) ;;
          '((rs, ws), o) <- STM.run_transaction (handle_tvar_tl2 rv) rollback_tl2 t0 ([], HMap.empty) ;;
          match o with
          | STM.Done a =>
              let locks := Mergesort.sort key_leb (to_list ws) in
              fold_left (fun (acc : itree E unit) '(existT _ (loc, idx) _) =>
                           acc ;; spinlock_tvar (STM.make_tvar (V idx) loc))
                        locks (Ret tt) ;;
              wv <- trigger (IncVersionClock (T := T) (V := V)) ;;
              validated <- fold_right (fun '(loc, idx) (t : itree E bool) =>
                                  '(_, ver, l) <- trigger (ReadTVarTL2 idx (STM.make_tvar (V idx) loc)) ;;
                                  if (l && is_none (read_cell loc idx ws)) || (rv <? ver)
                                  then Ret false
                                  else t)
                                (Ret true) rs ;;
              if negb validated
              then
                fold_left (fun (acc : itree E unit) '(existT _ (loc, idx) _) =>
                             acc ;; trigger (UnlockTVar idx (STM.make_tvar (V idx) loc)))
                          locks (Ret tt) ;;
                Ret None
              else
                fold_left (fun (acc : itree E unit) '(existT _ (loc, idx) v) =>
                             acc ;; trigger (WriteTVarTL2 idx (STM.make_tvar (V idx) loc) v wv))
                          locks (Ret tt) ;;
                Ret (Some a)
          | _ => Ret None
          end
      end.

End Transactions.

Section Store.

  Context {T : Type} (ltu : T -> T -> Prop) `{Ix_Correct T ltu} `{STM.TVarClass T}.
  Context {V : T -> Type}.
  Context {M : Type} `{HMap (@idx_key T T) (idx_key_type (tl2_cell V)) M}.
  Context `{Foldable M (sigT (@idx_key_type T T (tl2_cell V)))}.
  Context {E : Type -> Type} `{exceptE Err -< E}.

  (** The cell of [x] at index [idx], or a failure. *)
  Definition tl2_cell_of {idx : T} (x : STM.tvar (V idx)) (m : M) : itree E (tl2_cell V idx) :=
    match read_cell (STM.tvar_index (V idx) x) idx m with
    | Some c => Ret c
    | None => failwith "TL2: no such TVar"
    end.

  (** The shared store of TL2: the version clock and a cell per TVar. *)
  Definition handle_tl2 : tl2E T V ~> stateT (nat * M) (itree E) :=
    fun _ e '(vc, m) =>
      match e with
      | GetVersionClock => Ret (vc, m, vc)
      | IncVersionClock => Ret (S vc, m, S vc)
      | NewTVarTL2 idx v =>
          let n := Store.fresh ltu m in
          Ret (vc, write_cell n idx (v, 0, false) m, STM.make_tvar (V idx) n)
      | ReadTVarTL2 idx x => c <- tl2_cell_of x m ;; Ret (vc, m, c)
      | WriteTVarTL2 idx x v wv =>
          Ret (vc, write_cell (STM.tvar_index (V idx) x) idx (v, wv, false) m, tt)
      | TryLockTVar idx x =>
          '(v, wv, l) <- tl2_cell_of x m ;;
          if (l : bool)
          then Ret (vc, m, false)
          else Ret (vc, write_cell (STM.tvar_index (V idx) x) idx (v, wv, true) m, true)
      | UnlockTVar idx x =>
          '(v, wv, _) <- tl2_cell_of x m ;;
          Ret (vc, write_cell (STM.tvar_index (V idx) x) idx (v, wv, false) m, tt)
      end.

End Store.

(** Run a forking program of transactions with TL2, round-robin, each
    event of a transaction a step of its own; returns the version clock
    and the final store. *)
Definition run_tl2 {T} {ltu : T -> T -> Prop} `{Ix_Correct T ltu} `{STM.TVarClass T}
  {V : T -> Type}
  (t1 : itree (transactionE (STM.stmE T V) +' forkE) unit)
  : itree (exceptE Err) (nat * halist (@idx_key T T) (idx_key_type (tl2_cell V)) * unit) :=
  let t2 : itree (forkE +' tl2E T V) unit :=
    interp (case_ (tl2 ltu (M := halist (@idx_key T T) (idx_key_type V))) handle_trigger) t1 in
  let t3 : itree (tl2E T V) unit := schedule_rr [t2] in
  let t4 : stateT _ (itree (exceptE Err)) _ :=
    interp_state (fun _ e => handle_tl2 ltu
                   (M := halist (@idx_key T T) (idx_key_type (tl2_cell V))) _ e) t3 in
  t4 (0, HMap.empty).
