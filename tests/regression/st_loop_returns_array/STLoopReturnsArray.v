(** A local loop helper in an ST action returning an array: its body
    was lowered against the enclosing action's result ([nat]) on [main],
    and, once a sequential monad's result stopped looking erased, against
    the monad type itself (typed-fit check: an [ST.array] put in a slot of
    type [itree]).  The helper's body returns the monad's result type.
    Ephyra round 43.  Expected: [t] is 3. *)

From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.Std.NatInt Monad.ITree Monad.Error.
From Crane Require Monad.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Module STLoopReturnsArray.

Notation E0 R := (ST.stE R (fun _ : nat => bool) +' exceptE Err).

Definition v {R : ST.Refs} (p : ST.ref bool) (i : nat) : itree (E0 R) nat :=
  a <- ST.new_array 3 false ;;
  let fix h (k : nat) (q : ST.array bool) : itree (E0 R) (ST.array bool) :=
    match k with
    | O => Ret q
    | S k' => ST.write_array q (Nat.modulo k' 3) true ;; h k' q
    end in
  b <- h i a ;;
  n <- ST.array_length b ;;
  x <- ST.read_array b 1 ;;
  Ret (if x then n else 0).

(** Run an ST program given polymorphic in its references. *)
Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

(** In C++ running a program is calling it. *)
#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

Definition t : nat :=
  run_st (fun R => r <- ST.new_ref true ;; @v R r 4).

End STLoopReturnsArray.

Crane Extraction "st_loop_returns_array" STLoopReturnsArray.
