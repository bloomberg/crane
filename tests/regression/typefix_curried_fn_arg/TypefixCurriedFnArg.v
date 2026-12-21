(** From qedb's verified SQL parser (Parser/Symbols.v's [rule_entry]
    without the [@id T f] annotation): an action of type
    [curried [Y] (value X)], a type-level fixpoint, takes a child's value
    of function type ([value Y = nat -> nat], [fun g => g 4]). [rule]'s
    lambda [fun vs => Sem (uncurry ...)] is stored in a slot that erases
    its parameter ([vals ys], a box) but keeps its result ([sem x]); the
    parameter stays a box rather than being read back at the result type.
    The child's closure ([fun n => n + 1]) goes through [sem] and [unsem]
    boxed and is read at [nat -> nat]. Expected: [test] is 5. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.
Module TypefixCurriedFnArg.
Inductive nt : Type := X | Y.
Definition value (x : nt) : Type := match x with X => nat | Y => nat -> nat end.
Inductive sem (x : nt) : Type := Sem (v : value x).
Arguments Sem {x} v.
Definition unsem {x} (s : sem x) : value x := match s with Sem v => v end.
Fixpoint vals (ys : list nt) : Type :=
  match ys with [] => unit | y :: ys' => (sem y * vals ys')%type end.
Fixpoint curried (ys : list nt) (R : Type) : Type :=
  match ys with [] => R | y :: ys' => value y -> curried ys' R end.
Fixpoint uncurry (ys : list nt) (R : Type) : curried ys R -> vals ys -> R :=
  match ys return curried ys R -> vals ys -> R with
  | [] => fun r _ => r
  | y :: ys' => fun f vs => uncurry ys' R (f (unsem (fst vs))) (snd vs)
  end.
Definition entry : Type := { p : nt * list nt & vals (snd p) -> sem (fst p) }.
Definition rule (x : nt) (ys : list nt) (f : curried ys (value x)) : entry :=
  existT _ (x, ys) (fun vs => Sem (uncurry ys (value x) f vs)).
Definition run (e : entry) (vs : vals (snd (projT1 e))) : sem (fst (projT1 e)) := projT2 e vs.
Definition ey : entry := rule Y [] (fun n => n + 1).
Definition ex : entry := rule X [Y] (fun g => g 4).
Definition test : nat := match run ex (run ey tt, tt) with Sem v => v end.
End TypefixCurriedFnArg.
Crane Extraction "typefix_curried_fn_arg" TypefixCurriedFnArg.
