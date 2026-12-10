(** Crane bug: an ST action whose result is discarded ([_ <- (...) ;;])
    and which runs two local loops in turn, the first effect-free with an
    accumulator it never reads, the second allocating an array, fails the
    IR check: "in act, a lambda, a mode is recorded of _x0, which is no
    parameter".  The C++ Crane prints without the check is right ([t = 1]).
    Each part is needed: without the outer bind, without [h]'s call before
    [g], or without [g]'s [new_array] the check passes.
    Found by cranefuzz (round 44, FZ_ST + FZ_GLOBAL, seed 44006); the
    reduction no longer needs [run_global] or the environment events.
    Expected: extraction passes [CRANE_CHECK_IR] and [t = 1]. *)
From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.NatInt Monads.ITree Monads.Error.
From Crane Require Monads.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Module StDiscardedBindParamMode.

Notation E0 R := (ST.stE R (fun _ : nat => nat) +' exceptE Err).

Definition act {R : ST.Refs} : itree (E0 R) nat :=
  _ <- (let fix h (k acc : nat) : itree (E0 R) nat :=
          match k with O => Ret 3 | S k' => h k' 0 end in
        y <- h 5 1 ;;
        let fix g (k acc : nat) : itree (E0 R) nat :=
          match k with O => Ret 0 | S k' => _ <- ST.new_array 3 acc ;; g k' 0 end in
        g 1 0) ;;
  Ret 1.

(** Run an ST program given polymorphic in its references. *)
Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

(** In C++ running a program is calling it. *)
#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

Definition t : nat := run_st (fun R => @act R).

End StDiscardedBindParamMode.

Crane Extraction "st_discarded_bind_param_mode" StDiscardedBindParamMode.
