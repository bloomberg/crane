(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** An STM TVar holding a function.  Mapping [new_tvar] and [write_tvar]
    to [stm::newTVar(%a0)] and [stm::writeTVar(%a0, %a1)] deduced the
    variable's element type from the value; a function value is a lambda,
    so [new_tvar (fun x => x)] made a [TVar<(lambda)>] where the program's
    type is [TVar<crane::fn<uint64_t(uint64_t)>>] -- "no viable
    conversion" -- and [write_tvar] of a lambda into a
    [TVar<crane::fn<...>>] found no overload.  [new_tvar] now names the
    TVar's value type, [stm::newTVar<A>], and [stm::writeTVar] converts to
    it. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From Crane Require Import Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Corelib Require Import PrimString PrimInt63.
From Crane Require Import Mapping.Std Monad.ITree.
From Crane Require Monad.STM.

Module STMTvarOfFunction.

Open Scope itree_scope.

(** Every TVar holds a function on numbers. *)
Notation V := (fun _ : nat => nat -> nat).

Section Programs.
Context {R : STM.TVars}.

Definition fntv : itree (STM.stmE R V) nat :=
  a <- STM.new_tvar (fun x : nat => x) ;; f <- STM.read_tvar a ;; Ret (f 1).
Definition created : itree (STM.runStmE R V) nat := STM.atomically fntv.

Definition fnw : itree (STM.stmE R V) nat :=
  a <- STM.new_tvar S ;; STM.write_tvar a (fun x => x + 2) ;; f <- STM.read_tvar a ;; Ret (f 1).
Definition written : itree (STM.runStmE R V) nat := STM.atomically fnw.

End Programs.

End STMTvarOfFunction.

Crane Extraction "stm_tvar_of_function" STMTvarOfFunction.
