(** Crane bug: compile error under the test suite's [-Werror], "variable
    '_x0' set but not used".  The case that the fix of
    [st_unused_bind_same_name_werror] leaves: [z] is never read, an enclosing
    scope has another unused binding, [b], of the same fallback name, and so
    has the local fixpoint [h] an unused parameter.  Dead stores are decided
    per declaration only for a name that declarations alone bind
    ([distinct] in dead_stores.ml); the likely cause is that a parameter of
    that name, later printed without one, rules it out.  With [h]'s step
    passing its parameters on unchanged, it compiles.
    Found by cranefuzz (round 53, FZ_ST FZ_GLOBAL mode, seed 53009).
    Expected: compiles; [t = 9]. *)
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

Module StUnusedBindLocalFixParamWerror.
Notation E0 R := (ST.stE R (fun _ : nat => nat) +' exceptE Err).

Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

Definition p {R : ST.Refs} : itree (E0 R) nat :=
  r <- ST.new_ref 0 ;;
  a <- ST.new_array 3 9 ;;
  q <- ST.new_ref 1 ;;
  w <- (if Nat.ltb 3 2 then Ret 1
        else
          (v <- ST.read_ref r ;;
           let fix h (k i j : nat) : itree (E0 R) nat :=
             match k with
             | O => Ret 9
             | S k' => h k' (Nat.modulo (9 + 2) 1000) j
             end in
           y1 <- h 4 v 1 ;;
           y2 <- h 4 y1 1 ;;
           x <- ST.read_array a (Nat.modulo v 3) ;;
           z <- (if Nat.ltb 1 (Nat.min x y2) then ST.write_ref r 2 ;; Ret 7
                 else (ST.write_ref r 3 ;; Ret 4)) ;;
           Ret y2)) ;;
  b <- ST.read_ref q ;;
  Ret w.

Definition t : nat := run_st (fun R => @p R).
End StUnusedBindLocalFixParamWerror.

Crane Extraction "st_unused_bind_local_fix_param_werror" StUnusedBindLocalFixParamWerror.
