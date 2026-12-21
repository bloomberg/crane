(** Crane bug (Ephyra round 33, FZ_RANK2, pre-existing, not minimised):
    Expected: extracts.  Actual: Crane IR check (typed fit): an argument of an unrelated type put in a slot (argument, unrelated), under CRANE_CHECK_IR. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Import Mapping.Std.
From Stdlib Require Uint63.
From Corelib Require PrimArray.
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Stdlib Require Import List ZArith NArith Ascii Strings.String Sumbool Compare_dec.
Import ListNotations.
Local Open Scope nat_scope.
Infix "mod" := Nat.modulo (at level 40, no associativity).
Infix "/" := Nat.div.

Module Rank2TypedFitArgumentUnrelated.

Inductive tree : Type := Leaf : tree | Node : tree -> nat -> tree -> tree.
Record pt : Type := mkpt { px : nat; py : bool }.
Fixpoint tree_obs (t : tree) : nat :=
  match t with
  | Leaf => 1
  | Node l v r => (tree_obs l * 7 + v + tree_obs r * 3) mod 10007
  end.
Fixpoint tins (n : nat) (t : tree) : tree :=
  match t with
  | Leaf => Node Leaf n Leaf
  | Node l v r => if Nat.ltb n v then Node (tins n l) v r else Node l v (tins n r)
  end.
Class Sz (A : Type) := { sz : A -> nat }.
#[global] Instance sz_nat : Sz nat := { sz n := n }.
#[global] Instance sz_bool : Sz bool := { sz b := if b then 1 else 0 }.
#[global] Instance sz_tree : Sz tree := { sz := tree_obs }.
#[global] Instance sz_list {A : Type} `{Sz A} : Sz (list A) :=
  { sz l := fold_left (fun a x => (a + sz x) mod 10007) l 0 }.
#[global] Instance sz_pair {A B : Type} `{Sz A} `{Sz B} : Sz (A * B) :=
  { sz p := (sz (fst p) * 3 + sz (snd p)) mod 10007 }.
Inductive ptree (A : Type) : Type := PLeaf : ptree A | PNode : ptree A -> A -> ptree A -> ptree A.
Arguments PLeaf {A}.
Arguments PNode {A} _ _ _.
Fixpoint pmap {A B : Type} (f : A -> B) (t : ptree A) : ptree B :=
  match t with PLeaf => PLeaf | PNode l x r => PNode (pmap f l) (f x) (pmap f r) end.
Fixpoint pfold {A B : Type} (f : B -> A -> B) (t : ptree A) (acc : B) : B :=
  match t with PLeaf => acc | PNode l x r => pfold f r (f (pfold f l acc) x) end.
Fixpoint psize {A : Type} (t : ptree A) : nat :=
  match t with PLeaf => 0 | PNode l _ r => S (psize l + psize r) end.
CoInductive stream : Type := SCons : nat -> stream -> stream.
CoFixpoint sconst (n : nat) : stream := SCons n (sconst n).
CoFixpoint sfrom (n : nat) : stream := SCons n (sfrom (S n)).
CoFixpoint smap (f : nat -> nat) (s : stream) : stream :=
  match s with SCons x r => SCons (f x) (smap f r) end.
Fixpoint stake (k : nat) (s : stream) : list nat :=
  match k with O => [] | S k' => match s with SCons x r => x :: stake k' r end end.
Definition shd (s : stream) : nat := match s with SCons x _ => x end.
Class Mon (A : Type) := { munit : A; mop : A -> A -> A }.
#[global] Instance mon_nat : Mon nat := { munit := 0; mop := Nat.add }.
#[global] Instance mon_bool : Mon bool := { munit := false; mop := orb }.
#[global] Instance mon_list {A : Type} : Mon (list A) := { munit := []; mop := @app A }.
#[global] Instance mon_pair {A B : Type} `{Mon A} `{Mon B} : Mon (A * B) :=
  { munit := (munit, munit); mop p q := (mop (fst p) (fst q), mop (snd p) (snd q)) }.
Definition mconcat {A : Type} `{Mon A} (l : list A) : A := fold_right mop munit l.
Definition st (A : Type) : Type := nat -> A * nat.
Definition sret {A : Type} (a : A) : st A := fun s => (a, s).
Definition sbind {A B : Type} (m : st A) (f : A -> st B) : st B := fun s => let (a, s') := m s in f a s'.
Definition sget : st nat := fun s => (s, s).
Definition sput (n : nat) : st unit := fun _ => (tt, Nat.modulo n 1000).
Record r3 : Type := mkr3 { ra : nat; rb : list nat; rc : bool }.
Definition stl (s : stream) : stream := match s with SCons _ r => r end.
Inductive rose : Type := RNode : nat -> list rose -> rose.
Fixpoint rose_obs (r : rose) : nat :=
  match r with RNode n ks => (n + fold_left (fun a k => (a * 3 + rose_obs k) mod 10007) ks 1) mod 10007 end.
Fixpoint rose_size (r : rose) : nat :=
  match r with RNode _ ks => S (fold_right (fun k a => rose_size k + a) 0 ks) end.
Fixpoint rose_map (f : nat -> nat) (r : rose) : rose :=
  match r with RNode n ks => RNode (f n) (map (rose_map f) ks) end.
Inductive mterm : Type := MLit : nat -> mterm | MAdd : mterm -> mlist -> mterm
with mlist : Type := MNil : mlist | MCons : mterm -> mlist -> mlist.
Fixpoint mt_obs (t : mterm) : nat :=
  match t with MLit n => n | MAdd a l => (mt_obs a * 5 + ml_obs l) mod 10007 end
with ml_obs (l : mlist) : nat :=
  match l with MNil => 1 | MCons t r => (mt_obs t * 3 + ml_obs r) mod 10007 end.
Record big7 : Type := mkbig7 { r7a : nat; r7b : bool; r7c : list nat; r7d : option nat; r7e : Z; r7f : pt; r7g : tree }.
Definition r7_obs (r : big7) : nat :=
  (r7a r + (if r7b r then 100 else 0) + fold_left Nat.add (r7c r) 0 * 3
   + (match r7d r with Some n => n * 7 + 1 | None => 0 end) + Z.to_nat (Z.abs (r7e r)) * 11
   + px (r7f r) * 13 + tree_obs (r7g r)) mod 10007.
Definition pick {A : Type} (b : bool) (x y : A) : A := if b then x else y.
Definition hd_or {A : Type} (d : A) (l : list A) : A := match l with [] => d | x :: _ => x end.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).
Definition nth_or {A : Type} (l : list A) (n : nat) (d : A) : A := nth n l d.

Definition i2n (i : PrimInt63.int) : nat := Z.to_nat (Uint63.to_Z i).
Definition n2i (n : nat) : PrimInt63.int := Uint63.of_Z (Z.of_nat n).
Definition i10007 : PrimInt63.int := Uint63.of_Z 10007%Z.
Record rs : Type := mkrs { sn : PrimString.string; sl : list nat }.
Inductive box (A : Type) : Type := Box : A -> box A.
Arguments Box {A}.
Inductive two (A : Type) : Type := Two : A -> A -> two A.
Arguments Two {A}.
Definition b2n (b : bool) : nat := if b then 1 else 0.
Definition ob_option {A : Type} (f : A -> nat) (o : option A) : nat := match o with Some x => S (f x) | None => 0 end.
Definition ob_list {A : Type} (f : A -> nat) (l : list A) : nat := fold_left (fun a x => (a * 3 + f x + 1) mod 10007) l 1.
Definition ob_box {A : Type} (f : A -> nat) (b : box A) : nat := match b with Box x => f x + 2 end.
Definition ob_two {A : Type} (f : A -> nat) (t : two A) : nat := match t with Two x y => (f x * 5 + f y) mod 10007 end.
Definition ob_ptree {A : Type} (f : A -> nat) (t : ptree A) : nat := pfold (fun a x => (a * 7 + f x) mod 10007) t 3.
Definition ntr (F G : Type -> Type) : Type := forall X, F X -> G X.
Definition compose_nt {F G H : Type -> Type} (a : forall X, F X -> G X) (b : forall X, G X -> H X) : forall X, F X -> H X :=
  fun X x => b X (a X x).
Definition lift_list {F G : Type -> Type} (h : forall X, F X -> G X) : forall X, list (F X) -> list (G X) :=
  fun X l => map (h X) l.
Record ntbox (F G : Type -> Type) : Type := mkNt { run_nt : forall X, F X -> G X }.
Arguments mkNt {F G} _.
Arguments run_nt {F G} _ _ _.


Definition sm (A : Type) : Type := nat -> A * nat.
Definition rd (A : Type) : Type := nat -> A.
Definition idm (A : Type) : Type := A.
Definition sm_ret {A : Type} (a : A) : sm A := fun s => (a, s).
Definition sm_bind {A B : Type} (m : sm A) (f : A -> sm B) : sm B := fun s => let (a, s') := m s in f a s'.
Definition sm_tick : sm unit := fun s => (tt, (s + 1) mod 1009).
Definition sm_get : sm nat := fun s => (s, s).
Definition ob_sm {A : Type} (f : A -> nat) (m : sm A) (s : nat) : nat := let (a, s') := m s in (f a * 7 + s') mod 10007.
Definition ob_rd {A : Type} (f : A -> nat) (r : rd A) (s : nat) : nat := f (r s) mod 10007.
Definition ob_idm {A : Type} (f : A -> nat) (x : idm A) (s : nat) : nat := (f x + s) mod 10007.


Definition mm9 : ntr sm sm := fun X m => m.

Definition t_2 : nat := (ob_sm (fun x => x) (compose_nt mm9 mm9 nat (sm_bind sm_get (fun n => sm_bind sm_tick (fun _ => sm_ret (n + 9))))) 6) mod 10007.

End Rank2TypedFitArgumentUnrelated.

Crane Extraction "rank2_typed_fit_argument_unrelated" Rank2TypedFitArgumentUnrelated.
