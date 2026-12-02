(** Crane bug (Ephyra round 40, pre-existing): a local helper [h], called
    twice with the same variable [y] for [acc], whose non-tail recursion
    Loopify makes a frame machine.  Local_closures (R4) drops [acc], which
    every call passes [y], and renames it [y] in the body; but the frame
    machine declares [acc] again, as a frame field ([auto [acc, k] = ...]),
    so the field is named [y] and shadows the outer [y] the base case reads
    ([Ret y] returned the field).  Expected: [t = 79] (44 + 35), as
    [vm_compute] gives; Crane gave 53. *)

From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.NatInt Monads.ITree Monads.Error.
From Crane Require Monads.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Set Crane Loopify.

Module LoopHelperParamRedeclaredByFrame.

Notation E0 R := (ST.stE R (fun _ : nat => nat) +' exceptE Err).

Definition g {R : ST.Refs} (y : nat) : itree (E0 R) nat :=
  let fix h (k acc : nat) : itree (E0 R) nat :=
    match k with
    | O => Ret y
    | S k' => w <- h k' 3 ;; Ret (w + acc)
    end in
  a <- h 5 y ;; b <- h 2 y ;; Ret (a + b).

(** Run an ST program given polymorphic in its references. *)
Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

(** In C++ running a program is calling it. *)
#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

Definition t : nat := run_st (fun R => @g R 16).

End LoopHelperParamRedeclaredByFrame.

Crane Extraction "loop_helper_param_redeclared_by_frame" LoopHelperParamRedeclaredByFrame.
