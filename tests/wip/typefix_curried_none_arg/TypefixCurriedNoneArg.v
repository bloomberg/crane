(** From qedb's verified SQL parser (Parser/Definitions.v's identity
    options, [fun _ p => (fst p, seq_restart None (snd p))]; Crane
    0aeb96658): a lambda whose type is a type-level fixpoint ([curried ys
    R], [R = option bool * opts]) is applied by [apply] to the argument
    [(Some true, Opts (Some 4) 2)], built under a boxed slot. The record
    [opts] is built with its field at the box's shape,
    [opts{std::make_optional<crane::obj>(crane::obj(4)), 2}], where
    [opts::start] is [std::optional<uint64_t>]: no viable conversion, it
    does not compile. The record counterpart of typefix_curried_none_obj
    (a constructor field declared at a closed type, fixed). The [None]
    passed to [restart] in [act] is already built at
    [std::optional<uint64_t>]. Expected: [test] is 1. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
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
