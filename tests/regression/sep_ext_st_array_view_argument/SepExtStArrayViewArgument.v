(** Crane bug: under Crane Separate Extraction, [ST.array_to_list a]
    calls the library's [ST::array_to_list(std::span<const A>)] (now in
    [ST.h]) with [std::move(a)], the array's [std::shared_ptr<std::vector>]
    itself: "no matching function for call to 'array_to_list'".  Crane
    Extraction into one file passes the read view [*a] and runs (12): the
    view of an argument is not applied to a call into another file.
    Found by cranefuzz (round 48, FZ_SEP FZ_ST FZ_ARRAYS mode, seed 48008:
    every case using array_to_list).
    Expected: compiles; [t = 12]. *)
From Stdlib Require Import PrimString List.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.Std.NatInt Monad.ITree Monad.Error.
From Crane Require Monad.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Module SepExtStArrayViewArgument.
Notation E0 R := (ST.stE R (fun _ : nat => nat) +' exceptE Err).
Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.
#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.
Definition t : nat := run_st (fun R => a <- ST.new_array (E := E0 R) 3 4 ;; l <- ST.array_to_list a ;; Ret (fold_left Nat.add l 0)).
End SepExtStArrayViewArgument.

Crane Separate Extraction SepExtStArrayViewArgument.
