(** A non-tail recursion Loopify makes a frame machine, whose frame keeps a
    reference [r] that a local loop helper [h11] captures and runs before
    the recursive call (Ephyra round 40, pre-existing).  The ownership plan
    withheld [r] for the whole body of [h11]'s let, so the frame copied [r]
    into [_after_h5{r}] while the C++ reading would move it, and
    CRANE_CHECK_IR failed extraction: "a frame save the plan decides keeps a
    local the C++ reading would move".  Fixed: past the bind whose
    continuation does not name [h11], [r] is owned again, and the frame
    moves it.  Expected: [t = 4]. *)

From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.Std.NatInt Monad.ITree Monad.Error.
From Crane Require Monad.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Set Crane Loopify.

Module FrameSaveClosureCapturedRef.

Notation T := (prod nat nat).
Notation E0 R := (ST.stE R (fun _ : nat => T) +' exceptE Err).

Definition g {R : ST.Refs} (q : ST.array T) (i : nat) : itree (E0 R) nat :=
  let fix h5 (k : nat) (q8 : ST.array T) : itree (E0 R) nat :=
    match k with
    | O => Ret 1
    | S k' =>
      r <- ST.new_ref (i, 0) ;;
      let fix h11 (j : nat) : itree (E0 R) nat :=
        match j with
        | O => Ret 0
        | S j' =>
          '(_, _) <- ST.read_array q8 0 ;;
          '(_, v) <- ST.read_ref r ;;
          ST.write_ref r (v + v, v) ;;
          h11 j'
        end in
      _ <- h11 2 ;;
      w <- h5 k' q8 ;;
      ST.write_ref r (w, w) ;;
      Ret (w + 1)
    end in
  h5 3 q.

(** Run an ST program given polymorphic in its references. *)
Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

(** In C++ running a program is calling it. *)
#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

Definition t : nat := run_st (fun R => a <- ST.new_array 3 (1, 1) ;; @g R a 4).

End FrameSaveClosureCapturedRef.

Crane Extraction "frame_save_closure_captured_ref" FrameSaveClosureCapturedRef.
