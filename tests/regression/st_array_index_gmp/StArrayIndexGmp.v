(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Under [Mapping.NatGMP], [ST] arrays whose sizes and indices are computed:
    a [mpz_class] variable is read as an integer as it is ([i.get_ui()]), an
    expression, of which GMP makes a template with no such member, once
    constructed ([mpz_class(i * 2).get_ui()]); read, written, swapped and
    read back as a list.
    Next to [st_array_size_gmp].
    Expected: compiles; [t1 = 1576], [t2 = 6393]. *)

From Stdlib Require Import List PrimString.
Import ListNotations.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.NatGMP Monad.ITree Monad.Error.
From Crane Require Monad.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Module StArrayIndexGmp.

Notation T := nat.
Notation E0 R := (ST.stE R (fun _ : nat => T) +' exceptE Err).

Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

(** An index that is an expression, of which GMP makes a template. *)
Definition reads (n i : nat) : nat :=
  run_st (fun R =>
    a <- ST.new_array (E := E0 R) (n + 1) 7 ;;
    ST.write_array a (i * 2) (n + 10) ;;
    ST.write_array a i 4 ;;
    x <- ST.read_array a (i * 2) ;;
    y <- ST.read_array a (n - i) ;;
    l <- ST.array_length a ;;
    Ret (x * 100 + y * 10 + l)).

Fixpoint fill {R : ST.Refs} (a : @ST.array R nat) (k : nat) : itree (E0 R) unit :=
  match k with
  | O => Ret tt
  | S k' => ST.write_array a k' (k' * k') ;; fill a k'
  end.

Definition t1 : nat := reads 5 2.
Definition t2 : nat := run_st (fun R =>
  a <- ST.new_array (E := E0 R) 6 0 ;; fill a 6 ;; ST.swap_array a 0 (2 + 3) ;;
  l <- ST.array_to_list a ;; Ret (fold_left (fun s x => s * 3 + x) l 0)).

End StArrayIndexGmp.

Crane Extraction "st_array_index_gmp" StArrayIndexGmp.
