(** Regression (from qedb's verified SQL parser, Parser/Definitions.v's
    identity options, [rule_entry] of [fun _ p => (fst p, seq_restart None (snd p))]):
    a lambda passed where [curried ys (value x)] is expected, a type-level
    fixpoint, with [value X = option bool * opts], is built boxed and
    builds a pair whose second component calls [restart None]. [restart]
    declares its parameter at the closed type [option nat], so the [None]
    is built at [std::optional<uint64_t>], not at the box's shape.
    Expected: [test] is 2. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.
Module TypefixCurriedNoneCall.
Record opts := Opts { start : option nat; step : nat }.
Definition restart (n : option nat) (o : opts) : opts := Opts n (step o).
Inductive nt : Type := X | Y.
Definition value (x : nt) : Type := match x with X => (option bool * opts)%type | Y => nat end.
Inductive sym : Type := A | B (x : nt).
Definition semty (s : sym) : Type := match s with A => nat | B x => value x end.
Fixpoint curried (ys : list sym) (R : Type) : Type :=
  match ys with [] => R | y :: ys' => semty y -> curried ys' R end.
Definition entry : Type := { x : nt & { ys : list sym & curried ys (value x) } }.
Definition rule_entry (x : nt) (ys : list sym) (f : curried ys (value x)) : entry :=
  existT _ x (existT _ ys f).
Definition e : entry := rule_entry X [A; B X] (fun _ p => (fst p, restart None (snd p)) : option bool * opts).
Definition test : nat := match e with existT _ _ (existT _ ys _) => length ys end.
End TypefixCurriedNoneCall.
Crane Extraction "typefix_curried_none_call" TypefixCurriedNoneCall.
