(** Crane bug: under [Mapping.NatGMP], [ST.new_array n x] writes its size
    as [static_cast<std::size_t>(n)], with [n] an [mpz_class], which has
    no conversion operator: "cannot convert 'mpz_class' to 'std::size_t'
    without a conversion operator".  The ST array operations assume
    [nat] is a machine integer, which the documentation does not say
    (NatGMP is listed as an independent choice of [nat]'s mapping); the
    index of [ST.read_array]/[ST.write_array] is the same.
    Found by cranefuzz (round 46, FZ_GMP FZ_ST mode, seed 46006).
    Expected: compiles; [t = 8]. *)

From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.NatGMP Monads.ITree Monads.Error.
From Crane Require Monads.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Module StArraySizeGmp.

Notation T := (prod nat nat).
Notation E0 R := (ST.stE R (fun _ : nat => T) +' exceptE Err).

Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

Definition t : nat :=
  run_st (fun R => a <- ST.new_array (E := E0 R) 3 (6, 2) ;; '(x, y) <- ST.read_array a 2 ;; Ret (x + y)).

End StArraySizeGmp.

Crane Extraction "st_array_size_gmp" StArraySizeGmp.
