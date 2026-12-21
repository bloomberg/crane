(** Under [Mapping.NatGMP] and [Set Crane Loopify], a non-tail-recursive
    local fix [h] whose body runs two local loops that capture its
    accumulator [acc] ([h31], tail-recursive, and [h37], non-tail) before
    its own recursive call failed extraction: "Crane IR check (frame
    save): a frame save the plan decides keeps a local the C++ reading
    would move".  The ownership plan withholds what a let-bound local
    fixpoint closes over until the bind it is outlived at; past that bind
    the fixpoint stayed among those withholding, so at [h37]'s bind [h31]
    still withheld [acc], and the frame saved for [h]'s call copied the
    [mpz_class] the C++ reading moves.  A fixpoint outlived at a bind now
    withholds nothing in its continuation, and [acc] is moved into the
    frame.  Under [Mapping.Std.NatInt] (a bit-copied [uint64_t]) nothing is
    moved, which is why only the GMP mapping showed it.
    Found by cranefuzz (round 46, FZ_GMP FZ_ST mode, seed 46006). *)
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.NatGMP Monad.ITree Monad.Error.
From Crane Require Monad.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Stdlib Require Import PrimString.
Import Monads.
Local Open Scope monad_scope.

Set Crane Loopify.

Module LoopifyFrameCapturedGmpLocal.

Notation E0 R := (ST.stE R (fun _ : nat => nat) +' exceptE Err).

Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

Definition g {R : ST.Refs} (c a : nat) : itree (E0 R) nat :=
  let fix h (k : nat) (acc : nat) : itree (E0 R) nat :=
    match k with
    | O => Ret 6
    | S k1 =>
        let fix h31 (j : nat) (b : nat) : itree (E0 R) nat :=
          match j with O => Ret 7 | S j1 => h31 j1 (b - acc) end in
        _ <- h31 1 a ;;
        let fix h37 (m : nat) (d : nat) : itree (E0 R) nat :=
          match m with O => Ret (1 - d) | S m1 => w <- h37 m1 acc ;; Ret (w + w) end in
        _ <- h37 2 acc ;;
        w <- h k1 a ;;
        Ret (w + acc)
    end in
  h c a.

Definition t : nat := run_st (fun R => @g R 2 10).

End LoopifyFrameCapturedGmpLocal.

Crane Extraction "loopify_frame_captured_gmp_local" LoopifyFrameCapturedGmpLocal.
