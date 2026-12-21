(** A bind in an ST action returning [unit] whose action is a conditional
    of two effectful branches each ending in [Ret] of a [nat]: the
    branches are a lambda declared [-> uint64_t] invoked in place, but its
    [Ret]s were lowered against the enclosing action's [void] result,
    [return;] (non-void block should return a value).  Pre-existing on
    main.  Ephyra round 43.

    Fixed: a bind's action is lowered against its own result type.
    Expected: [t] is 1 ([z] is 4, even). *)

From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.Std.NatInt Monad.ITree Monad.Error.
From Crane Require Monad.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Module STBindConditionalInUnitAction.

Notation E0 R := (ST.stE R (fun _ : nat => bool) +' exceptE Err).

Definition v {R : ST.Refs} (p : ST.ref bool) (i : nat) : itree (E0 R) unit :=
  z <- (if Nat.ltb i 3 then
          ST.write_ref p false ;; Ret (i + 1)
        else
          b <- ST.read_ref p ;; Ret (if b then 4 else 5)) ;;
  ST.write_ref p (Nat.even z).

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

End STBindConditionalInUnitAction.

Crane Extraction "st_bind_conditional_in_unit_action" STBindConditionalInUnitAction.
