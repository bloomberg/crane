(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [Set Crane NonAtomicRc] is a promise that the program's values are used
    from one thread at a time.  A unit using [Monad.STM] breaks it even
    though it starts no thread itself: transactional memory exists to be
    shared by the threads its caller starts.  The driver pushes onto one
    TVar-held list from several [std::thread]s, so every [read_tvar] copies a
    count another thread is updating -- with a non-atomic count, cells are
    freed while still reachable.

    Crane withholds the request from such a unit (it keeps
    [std::shared_ptr] and warns [crane-non-atomic-rc-concurrent]), and the
    header checks [crane::rc_is_atomic] after its includes. *)

From Crane Require Import Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Corelib Require Import PrimString PrimInt63.
From Crane Require Import Mapping.Std Monad.ITree.
From Crane Require Monad.STM.
Set Crane NonAtomicRc.

Module NonatomicRcSTMShared.

Open Scope itree_scope.

Inductive lst : Set := Nil : lst | Cons : nat -> lst -> lst.

Fixpoint len (l : lst) : nat :=
  match l with Nil => 0 | Cons _ r => S (len r) end.

(** Every TVar holds a list. *)
Notation V := (fun _ : nat => lst).

Section Programs.
Context {R : STM.TVars}.

(** The events of a program: running transactions. *)
Notation stmIO := (STM.runStmE R V).

Definition make : itree stmIO (STM.tvar lst) := STM.atomically (STM.new_tvar Nil).

Definition push (t : STM.tvar lst) (n : nat) : itree stmIO unit :=
  STM.atomically (l <- STM.read_tvar t ;; STM.write_tvar t (Cons n l)).

Definition size (t : STM.tvar lst) : itree stmIO nat :=
  STM.atomically (l <- STM.read_tvar t ;; Ret (len l)).

End Programs.

End NonatomicRcSTMShared.

Crane Extraction "nonatomic_rc_stm_shared" NonatomicRcSTMShared.
