(** A term of a class that holds only types -- the [ST.Refs] or
    [STM.TVars] a program is polymorphic in -- is no C++ value: its binder
    is no parameter of a declaration, a lambda or a function type, and no
    call passes it.  [fun R => st_prog R 3] is a closure of no parameters,
    [crane::fn<uint64_t()>] stored, run where it is called: a lambda, a
    partial application, a stored one, one passed on, one applied to the
    library's [ST.cpp_refs] or to a bound class value.  Expected: 8 13 8 13
    5 6 7 18. *)

From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.NatInt Monads.ITree Monads.Error.
From Crane Require Monads.ST Monads.STM.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.

Module ContentFreeClassLambda.

Notation V := (fun _ : nat => nat).
Notation SE R := (ST.Event R V +' exceptE Err).
Notation TE R := (STM.runStmE R V +' exceptE Err).

(** An ST program: [n + 5] through a reference. *)
Definition st_prog {R : ST.Refs} (n : nat) : itree (SE R) nat :=
  r <- ST.new_ref n ;; v <- ST.read_ref r ;; Ret (v + 5).

(** An STM program: [n + 10] through a TVar. *)
Definition stm_prog {R : STM.TVars} (n : nat) : itree (TE R) nat :=
  x <- STM.atomically (STM.new_tvar n) ;; v <- STM.atomically (STM.read_tvar x) ;; Ret (v + 10).

(** Run an ST program given polymorphic in its references. *)
Definition run_st (f : forall R : ST.Refs, itree (SE R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.

(** Run an STM program given polymorphic in its TVars. *)
Definition run_stm (f : forall R : STM.TVars, itree (TE R) nat) : nat :=
  match observe (burn 1000 (STM.run f)) with RetF v => v | _ => 0 end.

(** In C++ running a program is calling it. *)
#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.
#[global] Instance run_stm_mapping : OperationMapping (Ref run_stm) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.

(** Lambdas. *)
Definition st_lambda : nat := run_st (fun R => @st_prog R 3).
Definition stm_lambda : nat := run_stm (fun R => @stm_prog R 3).

(** Partial applications of a global. *)
Definition st_partial (n : nat) : nat := run_st (fun R => @st_prog R n).
Definition stm_partial (n : nat) : nat := run_stm (fun R => @stm_prog R n).

(** A program stored in a pair and taken out. *)
Definition stored : (forall R : ST.Refs, itree (SE R) nat) * nat :=
  ((fun R => @st_prog R 0), 1).
Definition st_stored : nat := run_st (fst stored).

(** A program passed through a function. *)
Definition pass (f : forall R : ST.Refs, itree (SE R) nat) : nat := run_st f.
Definition st_passed : nat := pass (fun R => @st_prog R 1).

(** A program applied to the class value it is polymorphic in: to the one
    the library's runner takes, and to a bound one. *)
Definition applied (f : forall R : ST.Refs, itree (SE R) nat) : nat :=
  ST.run_cpp (f ST.cpp_refs).
Definition twice {R : ST.Refs} (f : forall R : ST.Refs, itree (SE R) nat) : itree (SE R) nat :=
  x <- f R ;; y <- f R ;; Ret (x + y).
Definition st_applied : nat := applied (fun R => @st_prog R 2).
Definition st_twice : nat := run_st (fun R => @twice R (fun R' => @st_prog R' 4)).

End ContentFreeClassLambda.

Crane Extraction "content_free_class_lambda" ContentFreeClassLambda.
