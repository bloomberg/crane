(** A loop helper reading a pair through one of two references it swaps:
    the read [*cur_p] is the mapped operation over a dereference, which
    starts with a prefix pointer operator.  Ephyra round 40: the
    [CRANE_CHECK_IR] check of where a spliced value begins with [*] did not
    look through the mapped operation and failed extraction.  The pair is
    taken apart as [auto [u, _] = *cur_q;]: the scrutinee is parenthesised
    only where a postfix operator follows it.  Expected: [t] is 19, as
    [vm_compute] gives. *)

From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.Std.NatInt Monad.ITree Monad.Error.
From Crane Require Monad.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Module STSwappedRefPairRead.

Notation T := (prod nat nat).
Notation E0 R := (ST.stE R (fun _ : nat => T) +' exceptE Err).

Definition g {R : ST.Refs} : itree (E0 R) nat :=
  r0 <- ST.new_ref (7, 9) ;;
  r1 <- ST.new_ref (5, 7) ;;
  let fix h (k acc : nat) (p q : ST.ref T) : itree (E0 R) nat :=
    match k with
    | O => Ret acc
    | S k' => '(u, _) <- ST.read_ref q ;; h k' (acc + u) q p
    end in
  h 3 2 r0 r1.

(** Run an ST program given polymorphic in its references. *)
Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

(** In C++ running a program is calling it. *)
#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

Definition t : nat := run_st (fun R => @g R).

End STSwappedRefPairRead.

Crane Extraction "st_swapped_ref_pair_read" STSwappedRefPairRead.
