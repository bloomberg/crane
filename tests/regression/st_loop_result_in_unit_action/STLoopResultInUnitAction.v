(** A local loop helper returning a value, defined in an ST action that
    returns [unit]: the helper's body was lowered against the enclosing
    action's [void] result, so its exit was [return;] in a lambda declared
    [-> uint64_t] (non-void block should return a value).  The helper's
    own result type, [itree E nat], names its events through an erased
    argument, which made it look erased.  Ephyra round 42.

    Fixed: a sequential monad's result is checked for erasure as its C++
    is, the result type alone.  Expected: [t] is 2, as [vm_compute]
    gives. *)

From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.Std.NatInt Monad.ITree Monad.Error.
From Crane Require Monad.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Module STLoopResultInUnitAction.

Notation E0 R := (ST.stE R (fun _ : nat => bool) +' exceptE Err).

Definition v {R : ST.Refs} (p : ST.ref bool) (i : nat) : itree (E0 R) unit :=
  let fix h (k acc : nat) : itree (E0 R) nat :=
    match k with
    | O => Ret (1 + acc)
    | S k' => ST.write_ref p (Nat.even acc) ;; h k' 0
    end in
  y <- h 5 i ;;
  ST.write_ref p (Nat.even y).

(** Run an ST program given polymorphic in its references. *)
Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

(** In C++ running a program is calling it. *)
#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

Definition t : nat :=
  run_st (fun R => r <- ST.new_ref true ;; @v R r 4 ;; b <- ST.read_ref r ;; Ret (if b then 1 else 2)).

End STLoopResultInUnitAction.

Crane Extraction "st_loop_result_in_unit_action" STLoopResultInUnitAction.
