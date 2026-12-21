(** Crane bug, found moving qedb's backend onto its own IR: [prefixed k l1]
    is a [consumer], a two-argument function type, written as a one-argument
    lambda [fun l2 => k (l1 ++ l2)].  The C++ lambda took one argument and
    called [k(l1.app(std::move(l2)))], so [k] got one of its two arguments
    and the lambda did not convert to [consumer].  Lowering read a function
    alias as no arrows at all in three places: the lambda's slot (a return
    slot stated no Core type, and the arity check did not unfold the alias),
    the arity of a local callee typed by the alias, and the self-call of a
    local fixpoint whose codomain is the alias, which was flattened past the
    fixpoint's own parameters.  Each now unfolds it: the lambda binds the
    alias's missing parameters, a local applied to fewer arguments than the
    alias takes leaves a closure, and a self-call applies what the fixpoint
    returns to the arguments past its parameters. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module PartialArgumentInLambda.

Definition consumer := list nat -> nat -> nat.
Definition prefixed (k : consumer) (l1 : list nat) : consumer := fun l2 => k (l1 ++ l2).
Definition sum_with (l : list nat) (n : nat) : nat := fold_left Nat.add l n.
Definition m : nat := prefixed sum_with [1] [2] 3.

(** An alias of a three-argument function, given one and two binders. *)
Definition c3 := nat -> nat -> nat -> nat.
Definition sum3 (a b c : nat) : nat := a + b + c.
Definition one_binder (k : c3) : c3 := fun a => k (a + 1).
Definition two_binders (k : c3) : c3 := fun a b => k (a + b) b.
Definition m1 : nat := one_binder sum3 1 2 3.
Definition m2 : nat := two_binders sum3 1 2 3.

(** A lambda passed where a parameter is typed by the alias. *)
Definition app3 (f : c3) : nat := f 1 2 3.
Definition m3 : nat := app3 (fun a => sum3 (a + 1)).

(** A local typed by the alias, applied to one of its two arguments. *)
Definition under (k : consumer) (l1 : list nat) : consumer :=
  let g := k l1 in fun l2 n => g n + length l2.
Definition m4 : nat := under sum_with [1] [2; 5] 3.

(** A local fixpoint returning the alias. *)
Definition m5 : nat :=
  let fix go (n : nat) : consumer :=
    match n with 0 => sum_with | S n' => fun l => go n' (0 :: l) end in
  go 3 [1] 2.

End PartialArgumentInLambda.

Crane Extraction "partial_argument_in_lambda" PartialArgumentInLambda.
