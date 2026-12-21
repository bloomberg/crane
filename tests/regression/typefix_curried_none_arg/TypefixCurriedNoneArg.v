(** Regression (from qedb's verified SQL parser, Parser/Definitions.v's
    identity options, [fun _ p => (fst p, seq_restart None (snd p))]): a
    lambda whose type is a type-level fixpoint ([curried ys R],
    [R = option bool * opts]) is applied by [apply] to the argument
    [(Some true, Opts (Some 4) 2)], built under a boxed slot. The record
    [opts] declares [start] at the closed type [option nat], so that field
    is built at [std::optional<uint64_t>] and the record is boxed whole;
    [act] reads the argument back at its concrete type. The record
    counterpart of typefix_curried_none_obj. Expected: [test] is 1. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.
Module TypefixCurriedNoneArg.
Record opts := Opts { start : option nat; step : nat }.
Definition restart (n : option nat) (o : opts) : opts := Opts n (step o).
Inductive sym : Type := A | B.
Definition semty (s : sym) : Type := match s with A => nat | B => (option bool * opts)%type end.
Fixpoint curried (ys : list sym) (R : Type) : Type :=
  match ys with [] => R | y :: ys' => semty y -> curried ys' R end.
Fixpoint apply (ys : list sym) (R : Type) : curried ys R -> R :=
  match ys with
  | [] => fun r => r
  | A :: ys' => fun f => apply ys' R (f 1)
  | B :: ys' => fun f => apply ys' R (f (Some true, Opts (Some 4) 2))
  end.
Definition act : curried [A; B] (semty B) :=
  fun _ p => (fst p, restart None (snd p)) : option bool * opts.
Definition test : nat :=
  match start (snd (apply [A; B] (semty B) act)) with None => 1 | Some k => k + 10 end.
End TypefixCurriedNoneArg.
Crane Extraction "typefix_curried_none_arg" TypefixCurriedNoneArg.
