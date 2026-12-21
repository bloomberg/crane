(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** An effectful operation inside an argument of a pure operation that
    ignores that argument: the argument is evaluated for its effect and
    discarded.  Where the argument was a [let] (an immediately invoked
    lambda) or an [if], the effect was dropped with it: the test for an
    effect took a lambda called in place as one not evaluated, and did not
    look inside statements. *)

From Crane Require Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
From Corelib Require Import PrimInt63.
From Stdlib Require List.

Axiom tick : int -> int.
Axiom tick_nat : nat -> nat.
Axiom guarded_div : nat -> nat -> nat.
Axiom second : int -> int -> int.

Module PureOpHiddenEffect.

Definition let_arg (n : int) : int := second (let m := tick n in PrimInt63.add m m) n.

Definition match_arg (b : bool) (n : int) : int := second (if b then tick n else tick (PrimInt63.add n 1)) n.

Definition direct_arg (n : int) : int := second (tick n) n.

(** The guarded remainder names the divisor twice when it is nonzero. *)
Definition repeated_divisor (n d : nat) : nat := Nat.modulo (tick_nat n) (tick_nat d).

(** Folding the literal zero-divisor branch discards the numerator's value. *)
Definition discarded_numerator (n : nat) : nat := guarded_div (tick_nat n) 0.

Definition branch_local (b : bool) (n d : nat) : nat :=
  if b then Nat.modulo (tick_nat n) (tick_nat d) else tick_nat n.

End PureOpHiddenEffect.

Require Crane.Extraction.
Import Crane.Mapping.Descriptor Crane.Mapping.Cpp List.ListNotations Crane.Cpp.
Import PrimString.PStringNotations.
Local Open Scope pstring_scope.

#[global] Instance tick_mapping : OperationMapping (Ref (@tick)) :=
  effect_cpp ["probe_tick.h"] ["x"] (Structured (Call "probe_tick" [] [Arg "x"])).
#[global] Instance tick_nat_mapping : OperationMapping (Ref (@tick_nat)) :=
  effect_cpp ["probe_tick.h"] ["x"] (Structured (Call "probe_tick_nat" [] [Arg "x"])).
#[global] Instance second_mapping : OperationMapping (Ref (@second)) :=
  {| operation_headers := [];
     operation_cpp := Structured (Arg "b");
     operation_contract := PureOperation (uses Ignore ["a"] ++ uses ReadCanonical ["b"]) ReturnValue [] |}.

Require Import Crane.Mapping.Std Crane.Mapping.Std.NatInt.
(** Use the NatInt body on an axiom so Rocq cannot reduce the call before
    the C++ passes see the literal divisor. *)
#[global] Instance guarded_div_mapping : OperationMapping (Ref (@guarded_div)) :=
  pure [] ["x"; "y"] (Cond (Binop NotEqual (Arg "y") (lit 0)) (Binop Div (Arg "x") (Arg "y")) (lit 0)).

Crane Extraction "pure_op_hidden_effect" PureOpHiddenEffect.
