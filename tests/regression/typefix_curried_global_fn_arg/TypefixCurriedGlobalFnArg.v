(** From qedb's verified SQL parser (Parser/Expressions.v's [rule NAtTail
    [] id_expr] read by [rule (NAtom h) [..; nt NAtTail] (fun e f => f e)]):
    as tests/regression/typefix_curried_fn_arg, an action of type
    [curried [Y] (value X)] takes a child's value of function type
    ([value Y = nat -> nat], [fun g => g 4]), but here the child's value is
    a global function ([rule Y [] succ1]) rather than a lambda. Passed at
    the boxed [curried [] (value Y)] through a coercion to an opaque type,
    the global is erased as the lambda is ([crane_erase_global<succ1>]),
    so the action reads it back at [nat -> nat]. Expected: [test] is 5. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.
Module TypefixCurriedGlobalFnArg.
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
Definition succ1 (n : nat) : nat := n + 1.
Definition ey : entry := rule Y [] succ1.
Definition ex : entry := rule X [Y] (fun g => g 4).
Definition test : nat := match run ex (run ey tt, tt) with Sem v => v end.
End TypefixCurriedGlobalFnArg.
Crane Extraction "typefix_curried_global_fn_arg" TypefixCurriedGlobalFnArg.
