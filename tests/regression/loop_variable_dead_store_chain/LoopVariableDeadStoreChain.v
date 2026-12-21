(** Ephyra round 40: a tail-recursive loop's
    accumulator, initialised from the parameter [x], is read only by a
    nested loop's argument that a chain of dead temporaries makes dead
    ([b], the unused reference [r]).  Dead_stores, which drops what a dropped
    store leaves unread round by round, stopped after a fixed few rounds:
    the parameter, unread, was written without its name, and the store
    [x = 0;] the loop makes on its tail call stayed (clang: use of
    undeclared identifier 'x'; in other shapes: variable 'cur_acc' set but
    not used).  Fixed: it goes on while a round drops a store.  Expected:
    [t = 0]. *)
From Stdlib Require Import PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Extraction Mapping.Std.NatInt Monad.ITree Monad.Error.
From Crane Require Monad.ST.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Monads.
Local Open Scope monad_scope.
Module LoopVariableDeadStoreChain.
Notation E0 R := (ST.stE R (fun _ : nat => nat) +' exceptE Err).
Definition g {R : ST.Refs} (x y : nat) : itree (E0 R) nat :=
  r0 <- ST.new_ref 2;;
  let x21 := Nat.modulo (y * Nat.modulo (x * 8) 97) 97 in
  let fix h (k acc : nat) (p : ST.ref nat) : itree (E0 R) nat :=
    match k with
    | O => Ret 0
    | S k' =>
      let fix h2 (j a : nat) (q : ST.ref nat) : itree (E0 R) nat :=
        match j with
        | O => Ret (y + 9)
        | S j' =>
          let b := Nat.modulo (a + Nat.modulo (j' + y) 1000) 1000 in
          r <- ST.new_ref (Nat.modulo (Nat.modulo (4 * 0) 97 + Nat.modulo (b * 4) 97) 1000);;
          h2 j' (3 - acc) q
        end in
      y35 <- h2 3 (Nat.min 6 k') p;;
      h k' 0 p
    end in
  h 4 x r0.
Definition run_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 1000 (ST.run f)) with RetF v => v | _ => 0 end.
#[global] Instance run_st_mapping : OperationMapping (Ref run_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)()"%pstring;
     operation_contract :=
       PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil)
         ReturnValue nil |}.
Definition t : nat := run_st (fun R => @g R 5 7).
End LoopVariableDeadStoreChain.
Crane Extraction "loop_variable_dead_store_chain" LoopVariableDeadStoreChain.
