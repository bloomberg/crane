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
Axiom second : int -> int -> int.

Module PureOpHiddenEffect.

Definition let_arg (n : int) : int := second (let m := tick n in PrimInt63.add m m) n.

Definition match_arg (b : bool) (n : int) : int := second (if b then tick n else tick (PrimInt63.add n 1)) n.

Definition direct_arg (n : int) : int := second (tick n) n.

End PureOpHiddenEffect.

Require Crane.Extraction.
Import Crane.Mapping.Descriptor Crane.Mapping.Cpp List.ListNotations Crane.Cpp.
Import PrimString.PStringNotations.
Local Open Scope pstring_scope.

#[global] Instance tick_mapping : OperationMapping (Ref (@tick)) :=
  effect_cpp ["probe_tick.h"] ["x"] (Structured (Call "probe_tick" [] [Arg "x"])).
#[global] Instance second_mapping : OperationMapping (Ref (@second)) :=
  {| operation_headers := [];
     operation_cpp := Structured (Arg "b");
     operation_contract := PureOperation (uses Ignore ["a"] ++ uses ReadCanonical ["b"]) ReturnValue [] |}.

Require Import Crane.Mapping.Std.
Crane Extraction "pure_op_hidden_effect" PureOpHiddenEffect.
