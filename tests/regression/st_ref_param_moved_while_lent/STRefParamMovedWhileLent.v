(** A local loop helper threading a reference it takes by value -- one a
    nested closure reads -- is not rewritten to capture the reference the
    caller passes it: the helper moves from its parameter, and the
    caller's reference, lent to it, is read after the call.  Ephyra round
    39.  Expected: [t] is 7, as [vm_compute] gives. *)

From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.NatInt Monads.ITree Monads.Error.
From Crane Require Monads.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Module STRefParamMovedWhileLent.

Notation E0 R := (ST.Event R (fun _ : nat => nat) +' exceptE Err).

(** [h2] swaps the references it threads, and [h9], nested in it, writes
    through one of them. *)
Definition g1 {R : ST.Refs} (p : ST.ref nat) : itree (E0 R) nat :=
  let fix h2 (k : nat) (p5 p6 : ST.ref nat) : itree (E0 R) nat :=
    match k with
    | O => Ret 0
    | S k' =>
      let fix h9 (j : nat) (p12 : ST.ref nat) : itree (E0 R) nat :=
        match j with
        | O => Ret 7
        | S j' => x <- ST.read_ref p5 ;; ST.write_ref p12 x ;; w <- h9 j' p12 ;; ST.write_ref p6 w ;; Ret w
        end in
      y <- h9 4 p5 ;; h2 k' p6 p5
    end in
  y <- h2 3 p p ;; x <- ST.read_ref p ;; Ret (x + y).

(** Run an ST program given polymorphic in its references. *)
Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

(** In C++ running a program is calling it. *)
#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

Definition t : nat := run_st (fun R => r <- ST.new_ref 2 ;; @g1 R r).

End STRefParamMovedWhileLent.

Crane Extraction "st_ref_param_moved_while_lent" STRefParamMovedWhileLent.
