(** Ephyra round 43 (generated, reduced by deleting declarations): a
    local fixpoint whose base case is a closed call, [nth_or] of a
    [fold_right] over a list of records one of which is not a value, inside
    a [fold_right]'s function.  Normalizing the whole body after
    Specialize's reductions of calls on constructors made the base case a
    value its call was then applied to ([nth_or_1(std::move(x))]: type
    'List<N>' does not provide a call operator).  Specialize now folds only
    what a reduction leaves around a reduced call.  Expected: [t] is 3, as
    [vm_compute] gives. *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Import Mapping.Std.
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Descriptor.
From Stdlib Require Uint63.
From Corelib Require PrimArray.
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Stdlib Require Import List ZArith NArith Ascii Strings.String Sumbool Compare_dec.
Import ListNotations.
Local Open Scope nat_scope.
Infix "mod" := Nat.modulo (at level 40, no associativity).
Infix "/" := Nat.div.
Inductive suit : Type := Hearts | Spades | Clubs.
Inductive maybe (A : Type) : Type := Nothing | Just (x : A).
Arguments Nothing {A}.
Arguments Just {A} x.
Definition mb_get {A : Type} (m : maybe A) (d : A) : A := match m with Nothing => d | Just x => x end.
Definition mb_to_list {A : Type} (m : maybe A) : list A := match m with Nothing => nil | Just x => cons x nil end.
Module TM.
Local Open Scope pstring_scope.
End TM.
Import TM.

Module ReducedCallClosedBaseCase.

Inductive tree : Type := Leaf : tree | Node : tree -> nat -> tree -> tree.
Record pt : Type := mkpt { px : nat; py : bool }.
Record r3 : Type := mkr3 { ra : nat; rb : list nat; rc : bool }.
Inductive mterm : Type := MLit : nat -> mterm | MAdd : mterm -> mlist -> mterm
with mlist : Type := MNil : mlist | MCons : mterm -> mlist -> mlist.
Fixpoint mt_obs (t : mterm) : nat :=
  match t with MLit n => n | MAdd a l => (mt_obs a * 5 + ml_obs l) mod 10007 end
with ml_obs (l : mlist) : nat :=
  match l with MNil => 1 | MCons t r => (mt_obs t * 3 + ml_obs r) mod 10007 end.
Record big7 : Type := mkbig7 { r7a : nat; r7b : bool; r7c : list nat; r7d : option nat; r7e : Z; r7f : pt; r7g : tree }.
Definition pick {A : Type} (b : bool) (x y : A) : A := if b then x else y.
Definition nth_or {A : Type} (l : list A) (n : nat) (d : A) : A := nth n l d.

Definition n2i (n : nat) : PrimInt63.int := Uint63.of_Z (Z.of_nat n).
Record rs : Type := mkrs { sn : PrimString.string; sl : list nat }.
Definition t : nat :=
  ((fun w50 : r3 => ra w50 + fold_left Nat.add (rb w50) 0 + (if rc w50 then 500 else 0)) (let fix go9 (l10 : (list N)) (acc11 : r3) {struct l10} : r3 := match l10 with [] => (mkr3 0%nat [] true) | e12 :: rest13 => (mkr3 3%nat [0%nat] false) end in go9 (fold_right (fun (e27 : (sum nat mterm)) (acc26 : (list N)) => (let fix go28 (l29 : (list mterm)) (acc30 : (list N)) {struct l29} : (list N) := match l29 with [] => (nth_or (fold_right (fun (e34 : rs) (acc33 : (list (list N))) => acc33) [(@nil N); (@nil N)] [(mkrs (PrimString.cat "q""q"%pstring ""%pstring) [7%nat]); (mkrs (PrimString.make (n2i 1) (n2i 0)) [5%nat]); (mkrs (PrimString.cat "zz9"%pstring ""%pstring) [2%nat; 8%nat; 3%nat; 12%nat])]) 11%nat (flat_map (mb_get (Just (fun k35 : {x : suit | True} => (@nil N))) (fun k36 : {x : suit | True} => (@nil N))) [(exist (fun _ : suit => True) Clubs I); (exist (fun _ : suit => True) Spades I)])) | e31 :: rest32 => go28 rest32 (match e31 with MLit ml37 => (mb_to_list (Just 1%N)) | MAdd ma38 mq39 => let mo40 := ml_obs mq39 in (let x41 := 0%nat in acc26) end) end in go28 (pick (match (exist (fun _ : (list rs) => True) (@nil rs) I) with exist _ sw42 _ => false end) (match e27 with inl sl43 => [(MLit 10%nat)] | inr sr44 => [(MLit 5%nat); (MLit 0%nat); (MLit 12%nat)] end) (mb_get (Just (@nil mterm)) [(MLit 7%nat); (MLit 4%nat)])) (mb_to_list (Just 2%N)))) (let x47 : ascii := (let (p48, q49) := (((@Nothing ({True} + {True})), 233%nat), (@inl (maybe big7) bool (@Nothing big7))) in (if true then """"%char else "z"%char)) in [9%N]) (mb_to_list (if ((fun k45 : (PrimArray.array nat) => false) (PrimArray.set (PrimArray.make (n2i 0) 238%nat) (n2i 4) 4%nat)) then (match 7%nat with O => (@Nothing (sum nat mterm)) | S m46 => (Just (@inl nat mterm 12%nat)) end) else (@Nothing (sum nat mterm))))) (mkr3 11%nat (@nil nat) false))).

End ReducedCallClosedBaseCase.

Crane Extraction "reduced_call_closed_base_case" ReducedCallClosedBaseCase.

