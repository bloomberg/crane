(** Under Crane Separate Extraction, a program that uses [STM.check] gets
    the library's own unit [STM.cpp], whose [check] is
      void check(bool b) { if (b) { return; } stm::retry<std::monostate>(); }
    [STM.h]/[STM.cpp] did not include the STM runtime ([stm_adapter.h]):
    only the TVar type mapping listed it, and [check] names no TVar.  Every
    STM operation mapping now lists [stm_adapter.h] among its headers.
    Found by cranefuzz (round 47, FZ_SEP FZ_STM mode, seed 47010).
    Expected: compiles; [t = 15]. *)
From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.Std.NatInt Monad.ITree Monad.Error.
From Crane Require Monad.STM.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Module SepExtStmCheckRuntimeHeader.
Notation V := (fun _ : nat => nat).
Notation TE R := (STM.runStmE R V +' exceptE Err).
Definition run_stm (f : forall R : STM.TVars, itree (TE R) nat) : nat :=
  match observe (burn 1000 (STM.run f)) with RetF v => v | _ => 0 end.
#[global] Instance run_stm_mapping : OperationMapping (Ref run_stm) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.
Definition prog {R : STM.TVars} (n : nat) : itree (TE R) nat :=
  x <- STM.atomically (STM.new_tvar n) ;;
  v <- STM.atomically (v <- STM.read_tvar x ;; STM.check (Nat.ltb v 100) ;; Ret v) ;;
  Ret (v + 10).
Definition t : nat := run_stm (fun R => @prog R 5).
End SepExtStmCheckRuntimeHeader.

Crane Separate Extraction SepExtStmCheckRuntimeHeader.
