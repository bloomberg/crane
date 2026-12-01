(** Crane bug (Ephyra round 39, FZ_ST, branch stm-unified; not minimised,
    pre-existing status not checked): [g1] passes the reference [p] twice to
    a local fixpoint nesting another, which writes through both.  Extraction
    fails the IR check: "moved value read: in g1, p is read after it is
    moved".  A sibling case failed "callable convention: the body moves out
    of p, which the plan lends it", likely the same root.  Expected: [t_1]
    is 0, as [vm_compute] gives. *)
From Crane Require Import Mapping.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List ZArith NArith Ascii Strings.String Sumbool Compare_dec.
Import ListNotations.
Local Open Scope nat_scope.
Infix "mod" := Nat.modulo (at level 40, no associativity).
Infix "/" := Nat.div.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Monads.ITree Monads.Error Monads.Indices.
From Crane Require Monads.ST.
Import Monads.
Local Open Scope monad_scope.

Module STRefParamMovedWhileLent.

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

Notation T := nat.
Notation E0 R := (ST.Event R (fun _ : nat => T) +' exceptE Err).
(* a record holding only a proof: one value, nothing at run time *)
Record Wit : Type := mkWit { wit_ok : 0 = 0 }.
Definition eval_st (f : forall R : ST.Refs, itree (E0 R) nat) : nat :=
  match observe (burn 100000 (ST.run f)) with RetF v => v | _ => 0 end.
From Crane Require Import Mapping.Descriptor.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
#[global] Instance eval_st_mapping : OperationMapping (Ref eval_st) :=
  {| operation_headers := nil; operation_cpp := Expr "%arg(f)({})"%pstring;
     operation_contract := PureOperation (cons {| argument_name := "f"%pstring; argument_use := ReadCanonical |} nil) ReturnValue nil |}.
Definition obs_t (v : T) : nat := v mod 1000.
Definition g1 {R : ST.Refs} (w : Wit) (p : ST.ref T) (q : ST.array T) (acc i : nat) : itree (E0 R) nat :=
  r1 <- ST.new_ref ((6 * ((9 + i) mod 1000)) mod 97);;
  let fix h2 (k3 : nat) (acc4 : nat) (p5 : ST.ref T) (p6 : ST.ref T) : itree (E0 R) nat :=
    match k3 with
    | O => Ret ((3 + acc4) mod 1000)
    | S km7 =>
          let x8 := ((km7 + km7) mod 1000) in
          let fix h9 (k10 : nat) (acc11 : nat) (p12 : ST.ref T) : itree (E0 R) nat :=
            match k10 with
            | O => Ret 7
            | S km13 =>
                  x14 <- ST.read_ref p5;;
                  x15 <- ST.read_ref p12;;
                  ST.write_ref p5 x8;;
                  ST.write_ref p12 ((x15 + x15) mod 1000);;
                  let x16 := (((7 - 1) + (Nat.min x8 8)) mod 1000) in
                  let x17 := (x14 - ((5 + acc4) mod 1000)) in
                  w18 <- h9 km13 (((9 + 7) mod 1000) - ((acc4 * x17) mod 97)) p12;;
                  ST.write_ref p6 w18;;
                  Ret ((w18 + (Nat.min x17 km7)) mod 1000)
            end in
          y19 <- h9 4 ((i + 3) mod 1000) p5;;
          h2 km7 ((((i * i) mod 97) + ((km7 * y19) mod 97)) mod 1000) p6 p5
    end in
  y20 <- h2 3 ((i * i) mod 97) p p;;
  ST.write_ref r1 (Nat.min ((2 + i) mod 1000) y20);;
  x21 <- ST.read_array q (acc mod 3);;
  Ret x21.

Definition st_1 {R : ST.Refs} : itree (E0 R) nat :=
  r0 <- ST.new_ref 2;;
  a0 <- ST.new_array 3 1;;
  ST.write_ref r0 ((((8 + 7) mod 1000) + ((1 + 0) mod 1000)) mod 1000);;
  Ret (Nat.min (8 - 8) ((5 + 4) mod 1000)).

Definition t_1 : nat := eval_st (fun R => @st_1 R).

End STRefParamMovedWhileLent.


Crane Extraction "st_ref_param_moved_while_lent" STRefParamMovedWhileLent.
