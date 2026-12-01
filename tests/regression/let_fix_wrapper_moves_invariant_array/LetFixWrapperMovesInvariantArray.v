(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A [let fix] over an array it passes unchanged, called twice, the array
    used again after (Ephyra round 35, FZ_ST + FZ_ARRAYS, seeds 3503 and
    3504; pre-existing, also at a27060583; not minimised).  [h1] is not
    loopified (its closure reads [q4]); its wrapper, which supplies the
    invariant array, is [h1_impl(h1_impl, k2, acc3, std::move(a0))], so the
    second call passes a moved-from [std::shared_ptr] and dereferences
    null: UBSan "reference binding to null pointer of type
    'std::vector<unsigned long long>'", a crash without it.  Fixed with
    [st_ref_param_moved_while_lent]: [Local_closures] no longer replaces a
    parameter the wrapper moves from by the variable its calls pass. *)

From Crane Require Import Mapping.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List ZArith NArith Ascii Strings.String Sumbool Compare_dec.
Import ListNotations.
Local Open Scope nat_scope.
Infix "mod" := Nat.modulo (at level 40, no associativity).
Infix "/" := Nat.div.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Monads.ITree Monads.Error Monads.Indices.
From Crane Require Monads.ST.
Import Monads.
Local Open Scope monad_scope.

Module LetFixWrapperMovesInvariantArray.
Notation T := nat.
Notation E0 R := (ST.stE R (fun _ : nat => T) +' exceptE Err).
(* a record holding only a proof: one value, nothing at run time *)
Record Wit : Type := mkWit { wit_ok : 0 = 0 }.
Definition eval_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 100000 (ST.run f)) with RetF v => v | _ => 0 end.
From Crane Require Import Mapping.Descriptor.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
#[global] Instance eval_st_mapping : OperationMapping (Ref eval_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract := PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil) ReturnValue nil |}.
Definition obs_t (v : T) : nat := v mod 1000.
Definition obs_list (l : list T) : nat := fold_left (fun s v => (s * 7 + obs_t v) mod 1000) l 0.
Definition mk_arr {R : ST.Refs} (v : T) : itree (E0 R) (ST.array T) := ST.new_array 3 v.
Definition pick_arr {R : ST.Refs} (b : bool) (x y : ST.array T) : ST.array T := if b then x else y.
Definition mk_empty {R : ST.Refs} : itree (E0 R) (ST.array T) := ST.empty_array.
Definition mk_of_list {R : ST.Refs} (xs : list T) : itree (E0 R) (ST.array T) := ST.array_of_list xs.
Definition st_1 {R : ST.Refs} : itree (E0 R) nat :=
  r0 <- ST.new_ref 2;;
  a0 <- ST.new_array 3 7;;
  let fix h1 (k2 : nat) (acc3 : nat) (q4 : ST.array T) : itree (E0 R) nat :=
    match k2 with
    | O => Ret acc3
    | S km5 =>
          y8 <- ST.for_each_with (seq 0 4) (Nat.min km5 3) (fun s7 j6 => v9 <- ST.read_array q4 (j6 mod 3);; Ret ((s7 * 5 + obs_t v9) mod 1000));;
          w10 <- h1 km5 ((3 + ((acc3 * 2) mod 97)) mod 1000) q4;;
          Ret ((w10 + (acc3 - km5)) mod 1000)
    end in
  y11 <- h1 5 (7 - 7) a0;;
  y12 <- h1 2 y11 a0;;
  z13 <- (if (Nat.eqb ((0 - y12) mod 3) (((y11 + y12) mod 1000) mod 3)) then
      e14 <- ST.array_of_list [];;
      let x15 := ((((y11 + y12) mod 1000) * 7) mod 97) in
      ST.for_each_with (seq 0 3) tt (fun _ j16 => ST.write_array a0 (j16 mod 3) j16);;
      ST.for_each_with (seq 0 0) tt (fun _ j17 => ST.write_array a0 (j17 mod 3) 2);;
      Ret y11
    else (
      a18 <- ST.new_array 3 y12;;
      Ret (Nat.min ((y11 + y12) mod 1000) y12)));;
  a19 <- ST.array_of_list [((z13 + z13) mod 1000); y11; (Nat.min 0 y11)];;
  Ret (((z13 + 5) mod 1000) - ((z13 + 1) mod 1000)).

Definition t_1 : nat := eval_st (fun R => @st_1 R).

End LetFixWrapperMovesInvariantArray.

Crane Extraction "let_fix_wrapper_moves_invariant_array" LetFixWrapperMovesInvariantArray.
