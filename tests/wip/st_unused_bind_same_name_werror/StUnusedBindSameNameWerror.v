(** Crane bug: compile error under the test suite's [-Werror].  A
    monadic bind of a conditional whose value is never read ([y]) is
    declared and only assigned:
      uint64_t _x0;
      if (n < 9) { r = 1; _x0 = n; } else { r = 3; _x0 = 2; }
    "variable '_x0' set but not used".  Crane drops such a variable, except
    here, where an enclosing scope declares another unused binding ([b])
    that gets the same fallback name: without [b], or with [y]'s bind in the same
    scope as [b]'s, it is dropped.  Variant of [unused_let_local_fix_werror].
    Found by cranefuzz (round 50, FZ_ST FZ_ARRAYS mode, seed 50010).
    Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Monad.ITree Monad.Error.
From Crane Require Monad.ST.
From Crane Require Import Mapping.Descriptor.
Import Monads PrimString.PStringNotations.
Local Open Scope monad_scope.
Local Open Scope nat_scope.


Module StUnusedBindSameNameWerror.
Notation E0 R := (ST.stE R (fun _ : nat => nat) +' exceptE Err).

Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

Definition p {R : ST.Refs} (n : nat) : itree (E0 R) nat :=
  r <- ST.new_ref 2 ;;
  z <- (if Nat.ltb n 5 then Ret 1
        else
          (y <- (if Nat.ltb n 9 then ST.write_ref r 1 ;; Ret n
                 else (ST.write_ref r 3 ;; Ret 2)) ;;
           Ret 6)) ;;
  b <- ST.read_ref r ;;
  Ret z.

Definition t : nat := run_st (fun R => @p R 3).
End StUnusedBindSameNameWerror.

Crane Extraction "st_unused_bind_same_name_werror" StUnusedBindSameNameWerror.
